const prefix = "/api/private/";
const cookieName = "__Host-night-notes";
const sessionSeconds = 8 * 60 * 60;
const maxFileBytes = 10 * 1024 * 1024;
const idPattern = /^[a-f0-9]{64}$/u;
const secretPattern = /^[A-Za-z0-9_-]{43}$/u;
const resourcePattern = /^versions\/([a-f0-9]{64})\/(index|(?:items|views)\/[a-f0-9]{64})$/u;
const versionPattern = /^versions\/([a-f0-9]{64})$/u;
const encoder = new TextEncoder();
const privateHeaders = {
  "Cache-Control": "private, no-store",
  "Content-Type": "application/json; charset=utf-8",
  "X-Content-Type-Options": "nosniff",
};

function json(value, status = 200, headers = {}) {
  return new Response(JSON.stringify(value), { status, headers: { ...privateHeaders, ...headers } });
}

function fail(error, status) {
  return json({ error }, status);
}

async function sha256(value) {
  const bytes = new Uint8Array(await crypto.subtle.digest("SHA-256", encoder.encode(value)));
  return Array.from(bytes, byte => byte.toString(16).padStart(2, "0")).join("");
}

async function matchesSecret(value, expected) {
  if (!secretPattern.test(value ?? "") || !idPattern.test(expected ?? "")) return false;
  const digest = await sha256(value);
  let difference = 0;
  for (let i = 0; i < digest.length; i++) difference |= digest.charCodeAt(i) ^ expected.charCodeAt(i);
  return difference === 0;
}

function cookie(value, seconds) {
  return `${cookieName}=${value}; Path=/; Secure; HttpOnly; SameSite=Lax; Max-Age=${seconds}`;
}

function sessionToken(request) {
  const parts = (request.headers.get("Cookie") ?? "").split(";");
  const value = parts.map(part => part.trim()).find(part => part.startsWith(cookieName + "="))?.slice(cookieName.length + 1);
  return secretPattern.test(value ?? "") ? value : null;
}

function secondsNow() {
  return Math.floor(Date.now() / 1000);
}

// Queries to this binding go to the primary D1 database so logout invalidates the token immediately.
async function signedIn(request, database) {
  const token = sessionToken(request);
  if (!token) return false;
  return Boolean(await database.prepare("SELECT 1 FROM owner_sessions WHERE token_hash = ? AND expires_at > ?")
    .bind(await sha256(token), secondsNow()).first());
}

async function credentials(request) {
  const length = Number(request.headers.get("Content-Length"));
  if (length < 1 || length > 4096 || !request.headers.get("Content-Type")?.startsWith("application/json")) return null;
  try { return await request.json(); } catch { return null; }
}

async function ownerAction(request, env, url, action) {
  if (request.method !== "POST" || request.headers.get("Origin") !== url.origin) return fail("forbidden", 403);
  const database = env.PRIVATE_DB;
  const token = sessionToken(request);
  if (action === "logout") {
    if (token) await database.prepare("DELETE FROM owner_sessions WHERE token_hash = ?").bind(await sha256(token)).run();
    return json({ signedIn: false }, 200, { "Set-Cookie": cookie("", 0) });
  }

  const data = await credentials(request);
  const verified = typeof data?.password === "string" && await matchesSecret(data.password, env.PRIVATE_OWNER_DIGEST);
  const expectedEmail = env.PRIVATE_OWNER_EMAIL?.trim().toLowerCase();
  if (!expectedEmail || typeof data?.email !== "string" || data.email.trim().toLowerCase() !== expectedEmail || !verified) {
    return fail("invalid-credentials", 401);
  }

  const newToken = btoa(String.fromCharCode(...crypto.getRandomValues(new Uint8Array(32))))
    .replace(/\+/gu, "-").replace(/\//gu, "_").replace(/=+$/u, "");
  const now = secondsNow();
  const changes = [database.prepare("DELETE FROM owner_sessions WHERE expires_at <= ?").bind(now)];
  if (token) changes.push(database.prepare("DELETE FROM owner_sessions WHERE token_hash = ?").bind(await sha256(token)));
  changes.push(database.prepare("INSERT INTO owner_sessions (token_hash, expires_at) VALUES (?, ?)")
    .bind(await sha256(newToken), now + sessionSeconds));
  await database.batch(changes);
  return json({ signedIn: true }, 200, { "Set-Cookie": cookie(newToken, sessionSeconds) });
}

function activeRelease(database) {
  return database.prepare("SELECT current_id, previous_id FROM private_release WHERE slot = 1").first();
}

function isActive(release, id) {
  return release?.current_id === id || release?.previous_id === id;
}

async function publish(request, env, url, path) {
  const token = request.headers.get("Authorization")?.match(/^Bearer ([A-Za-z0-9_-]{43})$/u)?.[1];
  if (!await matchesSecret(token, env.PRIVATE_PUBLISH_DIGEST)) return fail("unauthorized", 401);
  const database = env.PRIVATE_DB;
  const notes = env.PRIVATE_NOTES;
  const release = await activeRelease(database);
  if (path === "current") {
    const previous = release?.current_id ?? null;
    if (request.method === "GET") return json({ id: previous });
    if (request.method !== "PUT") return fail("method", 405);
    const data = await credentials(request);
    if (typeof data?.id !== "string" || !idPattern.test(data.id)) return fail("invalid-release", 400);
    if (data.id === previous) return json({ id: previous });
    if (data.previous !== previous || data.id === release?.previous_id) return fail("release-conflict", 409);
    const index = await notes.get(`versions/${data.id}/index`, "stream");
    if (!index) return fail("missing-index", 409);
    await index.cancel();
    const result = previous
      ? await database.prepare("UPDATE private_release SET current_id = ?, previous_id = ? WHERE slot = 1 AND current_id = ?")
        .bind(data.id, previous, previous).run()
      : await database.prepare("INSERT OR IGNORE INTO private_release (slot, current_id) VALUES (1, ?)").bind(data.id).run();
    if (result.meta.changes !== 1) return fail("release-conflict", 409);
    return json({ id: data.id, cleanup: release?.previous_id ?? null });
  }

  if (request.method === "PUT") {
    const version = resourcePattern.exec(path);
    if (!version) return fail("not-found", 404);
    if (isActive(release, version[1])) return fail("release-conflict", 409);
    const length = Number(request.headers.get("Content-Length"));
    if (length < 1 || length > maxFileBytes || !request.body
        || !request.headers.get("Content-Type")?.startsWith("application/json")) return fail("invalid-upload", 400);
    await notes.put(path, request.body);
    return json({ stored: true });
  }

  if (request.method === "DELETE") {
    const version = versionPattern.exec(path);
    if (!version) return fail("not-found", 404);
    if (isActive(release, version[1])) return fail("release-conflict", 409);
    const cursor = url.searchParams.get("cursor") || undefined;
    const page = await notes.list({ prefix: `${path}/`, limit: 25, cursor });
    await Promise.all(page.keys.map(key => notes.delete(key.name)));
    return json({ cursor: page.list_complete ? null : page.cursor });
  }

  return fail("method", 405);
}

async function readPrivate(request, env, path) {
  const activeSession = await signedIn(request, env.PRIVATE_DB);
  if (path === "session") return json({ signedIn: activeSession });
  if (!activeSession) return fail("unauthorized", 401);
  const release = await activeRelease(env.PRIVATE_DB);
  if (path === "current") {
    if (!release) return json(null);
    for (const id of [release.current_id, release.previous_id]) {
      if (!id) continue;
      const index = await env.PRIVATE_NOTES.get(`versions/${id}/index`, "stream");
      if (!index) continue;
      await index.cancel();
      return json({ id });
    }
    return fail("updating", 503);
  }

  const version = resourcePattern.exec(path);
  if (!version || !isActive(release, version[1])) return fail("not-found", 404);
  const body = await env.PRIVATE_NOTES.get(path, "stream");
  return body ? new Response(body, { headers: privateHeaders }) : json(null);
}

export default {
  async fetch(request, env) {
    const url = new URL(request.url);
    if (!url.pathname.startsWith(prefix)) return env.ASSETS.fetch(request);
    const path = url.pathname.slice(prefix.length);
    try {
      if (!env.PRIVATE_DB || !env.PRIVATE_NOTES || !env.PRIVATE_OWNER_EMAIL
          || !idPattern.test(env.PRIVATE_OWNER_DIGEST ?? "")) return fail("unavailable", 503);
      if (path.startsWith("publish/")) return await publish(request, env, url, path.slice("publish/".length));
      if (path === "login" || path === "logout") return await ownerAction(request, env, url, path);
      if (request.method !== "GET") return fail("method", 405);
      return await readPrivate(request, env, path);
    } catch {
      return fail("unavailable", 503);
    }
  },
};
