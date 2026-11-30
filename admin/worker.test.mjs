import assert from "node:assert/strict";
import { createHash, generateKeyPairSync, verify } from "node:crypto";
import { test } from "node:test";

import worker from "./worker.mjs";

const origin = "https://notebook-admin.example.test";
const { privateKey, publicKey } = generateKeyPairSync("rsa", { modulusLength: 2048 });
const env = {
  ADMIN_ORIGIN: origin,
  GITHUB_APP_CLIENT_ID: "Iv1.fixtureapp",
  GITHUB_APP_CLIENT_SECRET: "fixture-client-secret",
  GITHUB_APP_PRIVATE_KEY: privateKey.export({ type: "pkcs1", format: "pem" }),
  GITHUB_INSTALLATION_ID: "12345",
  SESSION_SECRET: "local-fixture-only-of-at-least-32-bytes",
  ASSETS: { fetch: () => new Response("admin static page") },
};
const commitId = "a".repeat(40);
const treeId = "b".repeat(40);
const blobId = "c".repeat(40);
const newCommitId = "d".repeat(40);
const newTreeId = "e".repeat(40);
const newBlobId = "f".repeat(40);
const original = "# 记录\n\n内容。";
const entries = [
  { path: "notes", type: "tree", mode: "040000" },
  { path: "notes/研究", type: "tree", mode: "040000" },
  { path: "notes/研究/已有.md", type: "blob", mode: "100644", sha: blobId, size: 16 },
  { path: "历史记录.md", type: "blob", mode: "100644", sha: blobId, size: 16 },
  { path: "旧导出.html", type: "blob", mode: "100644", sha: blobId, size: 32 },
  { path: "README.md", type: "blob", mode: "100644", sha: blobId, size: 16 },
  { path: "index.html", type: "blob", mode: "100644", sha: blobId, size: 32 },
  { path: "notes/研究/软链接.md", type: "blob", mode: "120000", sha: blobId, size: 16 },
  { path: ".github/workflows/deploy.yml", type: "blob", mode: "100644", sha: blobId, size: 16 },
];

function request(path, { method = "GET", cookie, requestOrigin, body, json } = {}, settings = env) {
  const headers = new Headers();
  if (cookie) headers.set("Cookie", cookie);
  if (requestOrigin) headers.set("Origin", requestOrigin);
  if (json) {
    headers.set("Content-Type", "application/json");
    body = JSON.stringify(json);
  }
  return worker.fetch(new Request(origin + path, { method, headers, body }), settings);
}

test("owner OAuth, management routes, atomic Git writes and conflict protection", async (t) => {
  const calls = [];
  let userId = 134767508;
  let headId = commitId;
  let changeBeforeRef = false;
  let loginChallenge;
  t.mock.method(globalThis, "fetch", async (input, init) => {
    const url = new URL(input);
    const data = typeof init?.body === "string" ? JSON.parse(init.body) : init?.body;
    const method = init?.method ?? "GET";
    calls.push({ method, url, data, headers: init?.headers });

    if (url.hostname === "github.com") {
      assert.equal(url.pathname, "/login/oauth/access_token");
      assert.equal(method, "POST");
      assert.equal(data.get("client_secret"), env.GITHUB_APP_CLIENT_SECRET);
      assert.equal(createHash("sha256").update(data.get("code_verifier")).digest("base64url"), loginChallenge);
      return Response.json({ access_token: "fixture-user-token" });
    }
    if (url.pathname === "/user") {
      assert.equal(init.headers.Authorization, "Bearer fixture-user-token");
      return Response.json({ id: userId, login: "SnowStone-White" });
    }
    if (url.pathname === "/app/installations/12345/access_tokens") {
      const jwt = init.headers.Authorization.slice("Bearer ".length);
      const [header, claims, signature] = jwt.split(".");
      assert.equal(JSON.parse(Buffer.from(header, "base64url")).alg, "RS256");
      const app = JSON.parse(Buffer.from(claims, "base64url"));
      assert.equal(app.iss, env.GITHUB_APP_CLIENT_ID);
      assert.ok(app.iat < Date.now()/1000 && app.exp < Date.now()/1000 + 600);
      assert.equal(verify("RSA-SHA256", Buffer.from(header + "." + claims), publicKey,
        Buffer.from(signature, "base64url")), true);
      assert.deepEqual(data, { repositories: ["ChatGPT-history"], permissions: { contents: "write" } });
      return Response.json({ token: "fixture-installation-token", expires_at: new Date(Date.now() + 3600_000) });
    }
    assert.equal(url.hostname, "api.github.com");
    assert.equal(init.headers.Authorization, "Bearer fixture-installation-token");
    const repoPrefix = "/repos/SnowStone-White/ChatGPT-history";
    assert.ok(url.pathname.startsWith(repoPrefix));
    const path = url.pathname.slice(repoPrefix.length);
    if (path === "/git/ref/heads/main") return Response.json({ object: { sha: headId } });
    if (path.startsWith("/git/commits/")) return Response.json({ tree: { sha: treeId } });
    if (path === "/git/trees/" + treeId) {
      assert.equal(url.searchParams.get("recursive"), "1");
      return Response.json({ tree: entries, truncated: false });
    }
    if (path === "/git/blobs/" + blobId) return Response.json({
      encoding: "base64", content: Buffer.from(original).toString("base64"),
    });
    if (path === "/git/blobs") return Response.json({ sha: newBlobId });
    if (path === "/git/trees") return Response.json({ sha: newTreeId });
    if (path === "/git/commits") {
      if (changeBeforeRef) headId = "0".repeat(40);
      return Response.json({ sha: newCommitId });
    }
    if (path === "/git/refs/heads/main") return Response.json({ object: { sha: newCommitId } });
    throw new Error("Unexpected mock request " + path);
  });

  const assets = await request("/");
  assert.equal(await assets.text(), "admin static page");
  assert.match(assets.headers.get("Content-Security-Policy"), /frame-ancestors 'none'/u);

  const sessionBefore = await request("/api/session");
  assert.deepEqual(await sessionBefore.json(), {
    configured: true, signedIn: false, repository: "SnowStone-White/ChatGPT-history", branch: "main",
    siteUrl: "https://snowstone-white.github.io/ChatGPT-history/",
  });
  assert.equal((await request("/api/notes")).status, 401);
  assert.equal((await request("/api/notes", {}, { ASSETS: env.ASSETS })).status, 503);

  async function authStart() {
    const response = await request("/auth/login");
    assert.equal(response.status, 302);
    const target = new URL(response.headers.get("Location"));
    assert.equal(target.origin, "https://github.com");
    assert.equal(target.searchParams.get("code_challenge_method"), "S256");
    loginChallenge = target.searchParams.get("code_challenge");
    assert.equal(target.searchParams.get("redirect_uri"), origin + "/auth/callback");
    const cookie = response.headers.getSetCookie()[0];
    assert.match(cookie, /HttpOnly; Secure; SameSite=Lax/u);
    return { state: target.searchParams.get("state"), cookie: cookie.split(";")[0] };
  }

  const rejectedState = await authStart();
  assert.equal((await request("/auth/callback?code=test&state=wrong", rejectedState)).headers.get("Location"), "/?auth=failed");
  assert.equal(calls.length, 0);

  userId = 555;
  const other = await authStart();
  const forbidden = await request("/auth/callback?code=test&state=" + other.state, other);
  assert.equal(forbidden.headers.get("Location"), "/?auth=denied");
  assert.ok(!forbidden.headers.getSetCookie().some(line => line.startsWith("__Host-notebook-session=")));

  userId = 134767508;
  const owner = await authStart();
  const callback = await request("/auth/callback?code=test&state=" + owner.state, owner);
  assert.equal(callback.headers.get("Location"), "/");
  const protectedCookie = callback.headers.getSetCookie().find(line => line.startsWith("__Host-notebook-session="));
  assert.match(protectedCookie, /HttpOnly; Secure; SameSite=Lax/u);
  const cookie = protectedCookie.split(";")[0];
  const user = { cookie };
  const mutation = { cookie, requestOrigin: origin };
  assert.equal((await (await request("/api/session", user)).json()).signedIn, true);
  assert.equal((await (await request("/api/session", { cookie: cookie + "x" })).json()).signedIn, false);
  assert.equal((await request("/api/note", {
    ...mutation, requestOrigin: "https://different.example.test", method: "DELETE",
    json: { path: "历史记录.md", sha: blobId },
  })).status, 403);

  const notes = await (await request("/api/notes", user)).json();
  assert.deepEqual(notes.categories, ["研究"]);
  assert.deepEqual(notes.files.map(file => file.path).sort(), ["notes/研究/已有.md", "历史记录.md", "旧导出.html"].sort());
  assert.equal(notes.files.find(file => file.path === "历史记录.md").editable, true);
  assert.equal(notes.files.find(file => file.path === "旧导出.html").editable, false);
  const opened = await request("/api/note?path=" + encodeURIComponent("历史记录.md"), user);
  assert.deepEqual(await opened.json(), { path: "历史记录.md", content: original, sha: blobId });
  const fileMethod = (method, path, sha, content) => request("/api/note", {
    ...mutation, method, json: { path, sha, content },
  });
  assert.equal((await fileMethod("DELETE", "index.html", blobId)).status, 400);
  assert.equal((await fileMethod("DELETE", "notes/../README.md", blobId)).status, 400);
  assert.equal((await fileMethod("DELETE", "notes/研究/软链接.md", blobId)).status, 404);
  assert.equal((await fileMethod("DELETE", "历史记录.md", "0".repeat(40))).status, 409);

  function upload(category, paths) {
    const form = new FormData();
    form.set("category", category);
    form.set("paths", JSON.stringify(paths));
    for (const [index, path] of paths.entries()) {
      form.append("files", new File(["fixture" + index], path.split("/").at(-1)));
    }
    return request("/api/upload", { ...mutation, method: "POST", body: form });
  }
  assert.equal((await upload("研究", ["../逃逸.md"])).status, 400);
  assert.equal((await upload("研究", [".隐藏.md"])).status, 400);
  assert.equal((await upload("研究", ["已有.md"])).status, 409);
  assert.equal((await upload("研究", ["与 .md", "与 .MD"])).status, 409);
  assert.equal((await upload("研究", ["新附件.svg"])).status, 400);

  const writeStart = calls.length;
  const uploaded = await upload("研究/子分类", ["新篇.md", "图表/页一.png"]);
  assert.equal(uploaded.status, 201);
  assert.equal((await uploaded.json()).commit, newCommitId);
  const posts = calls.slice(writeStart).filter(call => call.method === "POST");
  assert.equal(posts.length, 4);
  assert.deepEqual(posts.slice(0, 2).map(call => Buffer.from(call.data.content, "base64").toString()), ["fixture0", "fixture1"]);
  assert.equal(posts[2].data.base_tree, treeId);
  assert.deepEqual(posts[2].data.tree.map(({ path, sha }) => [path, sha]), [
    ["notes/研究/子分类/新篇.md", newBlobId], ["notes/研究/子分类/图表/页一.png", newBlobId],
  ]);
  assert.deepEqual(posts[3].data.parents, [commitId]);
  assert.deepEqual(calls.at(-1).data, { sha: newCommitId, force: false });
  assert.equal(calls.at(-1).method, "PATCH");

  const editing = await fileMethod("PUT", "历史记录.md", blobId, "# 已编辑");
  assert.equal(editing.status, 200);
  assert.equal((await editing.json()).commit, newCommitId);
  const unchanged = await fileMethod("PUT", "历史记录.md", blobId, original);
  assert.deepEqual(await unchanged.json(), { ok: true, changed: false, commit: commitId });
  assert.equal(calls.at(-1).method, "GET");

  const deleting = await fileMethod("DELETE", "旧导出.html", blobId);
  assert.equal(deleting.status, 200);
  const delTree = calls.findLast(call => call.method === "POST" && call.url.pathname.endsWith("/git/trees"));
  assert.deepEqual(delTree.data.tree, [{ path: "旧导出.html", mode: "100644", type: "blob", sha: null }]);

  changeBeforeRef = true;
  const conflicting = await fileMethod("DELETE", "历史记录.md", blobId);
  assert.equal(conflicting.status, 409);
  assert.equal(calls.at(-1).method, "GET");

  const loggedOut = await request("/auth/logout", { ...mutation, method: "POST" });
  assert.equal(loggedOut.status, 200);
  assert.ok(loggedOut.headers.getSetCookie().every(line => line.endsWith("Max-Age=0")));
});
