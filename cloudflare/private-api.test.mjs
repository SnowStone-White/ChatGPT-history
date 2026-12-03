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
    run: () => ({ meta: { changes: database.prepare(sql).run(...parameters).changes } }),
  });
  const assets = new Map();
  const owner = randomBytes(32).toString("base64url");
  const publisher = randomBytes(32).toString("base64url");
  const hash = value => createHash("sha256").update(value).digest("hex");
  const env = {
    PRIVATE_OWNER_EMAIL: "owner@example.com",
    PRIVATE_OWNER_DIGEST: hash(owner),
    PRIVATE_OWNER_PASSWORD_PEPPER: randomBytes(32).toString("hex"),
    PRIVATE_PUBLISH_DIGEST: hash(publisher),
    ASSETS: { fetch: () => new Response("Public page") },
    PRIVATE_DB: {
      prepare,
      async batch(statements) {
        database.exec("BEGIN");
        try {
          const results = statements.map(statement => statement.run());
          database.exec("COMMIT");
          return results;
        } catch (error) {
          database.exec("ROLLBACK");
          throw error;
        }
      },
    },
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
      const origin = path.startsWith("publish/") ? {} : { Origin: hostname };
      return worker.fetch(new Request(url, { method, headers: { ...origin, ...headers }, body }), env);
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

test("GitHub Pages uses a dedicated revocable bearer session, with CORS restricted to its origin", async t => {
  const { request, owner, publisher } = setup(t);
  const web = "https://snowstone-white.github.io";
  const headers = { Origin: web };
  const check = { "Access-Control-Request-Method": "POST", "Access-Control-Request-Headers": "authorization, content-type" };
  const preflight = await request("login", "OPTIONS", undefined, { ...headers, ...check });
  assert.equal(preflight.status, 204);
  assert.equal(preflight.headers.get("Access-Control-Allow-Origin"), web);
  assert.equal(preflight.headers.get("Access-Control-Allow-Credentials"), null);
  assert.match(preflight.headers.get("Vary"), /Access-Control-Request-Headers/u);
  for (const origin of ["null", "https://snowstone-white.github.io.example.com"]) {
    const rejected = await request("login", "OPTIONS", undefined, { ...check, Origin: origin });
    assert.equal(rejected.status, 403);
    assert.equal(rejected.headers.get("Access-Control-Allow-Origin"), null);
  }
  const garbage = await request("login", "OPTIONS", undefined, { ...headers, ...check, "Access-Control-Request-Headers": "x-forwarded-for" });
  assert.equal(garbage.status, 403);
  assert.equal(garbage.headers.get("Access-Control-Allow-Origin"), null);
  assert.equal((await request("publish/current", "GET", undefined, { ...headers, Authorization: `Bearer ${publisher}` })).status, 403);

  const login = { email: "owner@example.com", password: owner };
  assert.equal((await request("login", "POST", login, { Origin: "https://evil.example.com" })).status, 403);
  const response = await request("login", "POST", login, headers);
  assert.equal(response.status, 200);
  assert.equal(response.headers.get("Access-Control-Allow-Origin"), web);
  assert.equal(response.headers.get("Set-Cookie"), null);
  assert.equal(response.headers.get("Cache-Control"), "private, no-store");
  const { token } = await response.json();
  assert.match(token, /^[A-Za-z0-9_-]{43}$/u);
  const authenticated = { ...headers, Authorization: `Bearer ${token}` };
  assert.equal((await request("current", "GET", undefined, authenticated)).status, 200);
  assert.equal((await request("current", "GET", undefined, { Authorization: `Bearer ${token}` })).status, 401);
  assert.equal((await request("current", "GET", undefined, { Cookie: `__Host-night-notes=${token}` })).status, 401);
  const cookieLogin = await request("login", "POST", login);
  const cookieToken = cookieLogin.headers.get("Set-Cookie").split(";", 1)[0].split("=")[1];
  assert.equal((await request("current", "GET", undefined, { ...headers, Authorization: `Bearer ${cookieToken}` })).status, 401);
  const revoked = await request("logout", "POST", {}, authenticated);
  assert.equal(revoked.status, 200);
  const expired = await request("current", "GET", undefined, authenticated);
  assert.equal(expired.status, 401);
  assert.equal(expired.headers.get("Access-Control-Allow-Origin"), web);
});

test("setting and changing the owner password require reauthentication and revoke every old session", async t => {
  const { request, owner, publisher } = setup(t);
  const web = { Origin: "https://snowstone-white.github.io" };
  const email = "owner@example.com";
  const newPassword = "香草月光 café / waterfall";
  const login = (password, headers) => request("login", "POST", { email, password }, headers);
  const change = (password, newPassword, headers) => request("password", "POST", { password, newPassword }, headers);
  const preflight = await request("password", "OPTIONS", undefined, {
    ...web, "Access-Control-Request-Method": "POST", "Access-Control-Request-Headers": "authorization, content-type",
  });
  assert.equal(preflight.status, 204);
  assert.equal((await change(owner, newPassword, web)).status, 401);
  const cookie = (await login(owner)).headers.get("Set-Cookie").split(";", 1)[0];
  const { token } = await (await login(owner, web)).json();
  const browser = { ...web, Authorization: `Bearer ${token}` };
  assert.equal((await change(owner, newPassword, { ...browser, Origin: "https://other.example" })).status, 403);
  assert.equal((await change(publisher, newPassword, browser)).status, 401);
  assert.equal((await change(owner, "too short", browser)).status, 400);
  assert.equal((await change(owner, owner, browser)).status, 400);
  const changed = await change(owner, newPassword, browser);
  assert.equal(changed.status, 200);
  assert.deepEqual(await changed.json(), { signedIn: false });
  assert.equal((await request("current", "GET", undefined, browser)).status, 401);
  assert.equal((await request("current", "GET", undefined, { Cookie: cookie })).status, 401);
  assert.equal((await login(owner, web)).status, 401);
  assert.equal((await login(" " + newPassword, web)).status, 401);
  assert.equal((await request("login", "POST", { email: "other@example.com", password: newPassword }, web)).status, 401);
  const opened = await login(newPassword.normalize("NFD"), web);
  assert.equal(opened.status, 200);
  const next = { ...web, Authorization: `Bearer ${(await opened.json()).token}` };
  assert.equal((await request("current", "GET", undefined, next)).status, 200);
  const secondPassword = "apple forest ocean afternoon";
  const thirdPassword = "forest ocean midnight afternoon";
  const changes = await Promise.all([change(newPassword, secondPassword, next), change(newPassword, thirdPassword, next)]);
  assert.deepEqual(changes.map(response => response.status).sort(), [200, 401]);
  assert.equal((await login(newPassword, web)).status, 401);
  assert.equal((await login(changes[0].ok ? secondPassword : thirdPassword, web)).status, 200);
  assert.equal((await request("publish/current", "GET", undefined, { Authorization: `Bearer ${publisher}` })).status, 200);
});

test("too many login attempts from an address are rejected before further password checks", async t => {
  const { request, owner } = setup(t);
  const headers = { "CF-Connecting-IP": "192.0.2.1" };
  const email = "owner@example.com";
  for (let i = 0; i < 8; i++) {
    assert.equal((await request("login", "POST", { email, password: "test incorrect password" }, headers)).status, 401);
  }
  const throttled = await request("login", "POST", { email, password: owner }, headers);
  assert.equal(throttled.status, 429);
  assert.ok(Number(throttled.headers.get("Retry-After")) > 0);
  assert.equal((await request("login", "POST", { email, password: owner }, { "CF-Connecting-IP": "192.0.2.2" })).status, 200);
});

test("the Cloudflare site addresses lead to the canonical GitHub Pages website in API-only mode", async t => {
  const { request, env } = setup(t);
  env.PRIVATE_API_ONLY = "1";
  for (const [oldPath, expectedPath] of [
    ["/", ""], ["/private?note=sample", "private.html?note=sample"],
    ["/private.html?file=sample", "private.html?file=sample"],
    ["/read/example.md", "read/example.md.html"], ["/notes/category/example", "notes/category/example.html"],
  ]) {
    const response = await request(oldPath);
    assert.equal(response.status, 302);
    assert.equal(response.headers.get("Location"), "https://snowstone-white.github.io/ChatGPT-history/" + expectedPath);
  }
  assert.equal((await request("current")).status, 401);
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
