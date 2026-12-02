import assert from "node:assert/strict";
import { createHash, randomBytes } from "node:crypto";
import { readFileSync } from "node:fs";
import { DatabaseSync } from "node:sqlite";
import test from "node:test";
import worker from "./private-api.mjs";

function setup(t) {
  const database = new DatabaseSync(":memory:");
  t.after(() => database.close());
  database.exec(readFileSync(new URL("schema.sql", import.meta.url), "utf8"));
  const prepare = (sql, parameters = []) => ({
    bind: (...values) => prepare(sql, values),
    first: async () => database.prepare(sql).get(...parameters),
    run: async () => ({ meta: { changes: database.prepare(sql).run(...parameters).changes } }),
  });
  const assets = new Map();
  const owner = randomBytes(32).toString("base64url");
  const publisher = randomBytes(32).toString("base64url");
  const hash = value => createHash("sha256").update(value).digest("hex");
  const env = {
    PRIVATE_OWNER_EMAIL: "owner@example.com",
    PRIVATE_OWNER_DIGEST: hash(owner),
    PRIVATE_PUBLISH_DIGEST: hash(publisher),
    ASSETS: { fetch: () => new Response("Public page") },
    PRIVATE_DB: { prepare, batch: async statements => Promise.all(statements.map(statement => statement.run())) },
    PRIVATE_NOTES: {
      put: async (key, stream) => assets.set(key, await new Response(stream).arrayBuffer()),
      get: async key => assets.has(key) ? new Response(assets.get(key)).body : null,
      list: async ({ prefix }) => ({ list_complete: true, keys: [...assets.keys()].filter(key => key.startsWith(prefix)).map(name => ({ name })) }),
      delete: async key => assets.delete(key),
    },
  };
  const hostname = "https://night-notes-test.pages.dev";
  return {
    owner, publisher, env,
    request: (path, method, body, headers) => {
      const url = hostname + (path.startsWith("/") ? path : "/api/private/" + path);
      if (body !== undefined) {
        body = JSON.stringify(body);
        headers = { "Content-Type": "application/json", "Content-Length": String(Buffer.byteLength(body)), ...headers };
      }
      return worker.fetch(new Request(url, { method, headers: { Origin: hostname, ...headers }, body }), env);
    },
  };
}

test("the owner must authenticate for every protected route, including after logout", async t => {
  const { request, owner, publisher } = setup(t);
  const id = "a".repeat(64);
  const note = "b".repeat(64);
  const paths = ["current", `versions/${id}/index`, `versions/${id}/views/${note}`, `versions/${id}/items/${note}`];
  assert.equal(await (await request("/")).text(), "Public page");
  assert.deepEqual(await (await request("session")).json(), { signedIn: false });
  for (const path of paths) assert.equal((await request(path)).status, 401);
  const login = { email: "owner@example.com", password: owner };
  assert.equal((await request("login", "POST", { ...login, email: "other@example.com" })).status, 401);
  assert.equal((await request("login", "POST", { ...login, password: publisher })).status, 401);
  assert.equal((await request("login", "POST", login, { Origin: "https://other.example.com" })).status, 403);
  const accepted = await request("login", "POST", login);
  assert.equal(accepted.status, 200);
  const cookie = accepted.headers.get("Set-Cookie");
  assert.match(cookie, /^__Host-night-notes=[\w-]{43}; Path=\/; Secure; HttpOnly; SameSite=Lax; Max-Age=/u);
  const session = { Cookie: cookie.split(";", 1)[0] };
  assert.deepEqual(await (await request("session", "GET", undefined, session)).json(), { signedIn: true });
  assert.equal((await request("publish/current", "GET", undefined, session)).status, 401);
  assert.equal((await request("current", "GET", undefined, session)).headers.get("Cache-Control"), "private, no-store");
  assert.equal((await request("logout", "POST", {}, session)).status, 200);
  for (const path of paths) assert.equal((await request(path, "GET", undefined, session)).status, 401);
});

test("publication stages private assets, switches releases atomically and retains one prior version", async t => {
  const { request, owner, publisher } = setup(t);
  const publishing = { Authorization: `Bearer ${publisher}` };
  const revisions = ["a", "b", "c"].map(letter => letter.repeat(64));
  const note = "d".repeat(64);
  const index = { entries: [{ id: note, type: "markdown", title: "Sample" }] };
  const enter = await request("login", "POST", { email: "owner@example.com", password: owner });
  const session = { Cookie: enter.headers.get("Set-Cookie").split(";", 1)[0] };
  let previous = null;
  for (const id of revisions) {
    const target = `versions/${id}`;
    const update = { id, previous };
    assert.equal((await request("publish/current", "PUT", update, publishing)).status, 409);
    assert.equal((await request(`publish/${target}/index`, "PUT", index, publishing)).status, 200);
    assert.equal((await request(`publish/${target}/views/${note}`, "PUT", "<h1>Sample</h1>", publishing)).status, 200);
    assert.equal((await request(`${target}/index`, "GET", undefined, publishing)).status, 401);
    assert.equal((await request(`${target}/index`, "GET", undefined, session)).status, 404);
    const committed = await request("publish/current", "PUT", update, publishing);
    assert.equal(committed.status, 200);
    assert.equal((await committed.json()).cleanup, id === revisions[2] ? revisions[0] : null);
    assert.deepEqual(await (await request("current", "GET", undefined, session)).json(), { id });
    assert.deepEqual(await (await request(`${target}/index`, "GET", undefined, session)).json(), index);
    assert.equal((await request(`publish/${target}`, "DELETE", undefined, publishing)).status, 409);
    previous = id;
  }
  assert.equal((await request(`versions/${revisions[0]}/index`, "GET", undefined, session)).status, 404);
  assert.equal((await request(`versions/${revisions[1]}/index`, "GET", undefined, session)).status, 200);
  assert.equal((await request(`publish/versions/${revisions[0]}`, "DELETE", undefined, publishing)).status, 200);
});
