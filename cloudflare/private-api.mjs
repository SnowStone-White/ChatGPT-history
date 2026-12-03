const prefix = "/api/private/";
const website = new URL("https://snowstone-white.github.io/ChatGPT-history/");
const cookieName = "__Host-night-notes";
const sessionSeconds = 8 * 60 * 60;
const browserSessionSeconds = 60 * 60;
const attemptWindowSeconds = 10 * 60;
const attemptsPerAddress = 8;
// Verification and rotation must both fit the Pages Free CPU budget.
const passwordIterations = 15_000;
const ownerActions = ["login", "logout", "password"];
const maxFileBytes = 10 * 1024 * 1024;
const idPattern = /^[a-f0-9]{64}$/u;
const secretPattern = /^[A-Za-z0-9_-]{43}$/u;
const resourcePattern = /^versions\/([a-f0-9]{64})\/(index|(?:items|views)\/[a-f0-9]{64})$/u;
const versionPattern = /^versions\/([a-f0-9]{64})$/u;
const encoder = new TextEncoder();
const privateHeaders = {
  "Cache-Control": "private, no-store",
  "Content-Type": "application/json; charset=utf-8",
  Vary: "Origin",
  "X-Content-Type-Options": "nosniff",
};

function json(value, status = 200, headers = {}) {
  return new Response(JSON.stringify(value), { status, headers: { ...privateHeaders, ...headers } });
}

function fail(error, status) {
  return json({ error }, status);
}

function hex(bytes) {
  return Array.from(bytes, byte => byte.toString(16).padStart(2, "0")).join("");
}

async function sha256(value) {
  return hex(new Uint8Array(await crypto.subtle.digest("SHA-256", encoder.encode(value))));
}

function sameDigest(actual, expected) {
  let difference = 0;
  for (let i = 0; i < actual.length; i++) difference |= actual.charCodeAt(i) ^ expected.charCodeAt(i);
  return difference === 0;
}

async function matchesSecret(value, expected) {
  if (!secretPattern.test(value ?? "") || !idPattern.test(expected ?? "")) return false;
  return sameDigest(await sha256(value), expected);
}

function ownerPassword(value) {
  if (typeof value !== "string" || value.length > 256) return null;
  const normalized = value.normalize("NFC");
  const length = [...normalized].length;
  return length >= 15 && length <= 128 && normalized.trim() && !/[\r\n]/u.test(normalized) ? normalized : null;
}

async function passwordDigest(password, salt, pepper) {
  const key = await crypto.subtle.importKey("raw", encoder.encode(password), "PBKDF2", false, ["deriveBits"]);
  const derived = await crypto.subtle.deriveBits({
    name: "PBKDF2", salt: encoder.encode(salt), hash: "SHA-256", iterations: passwordIterations,
  }, key, 256);
  const signingKey = await crypto.subtle.importKey("raw", encoder.encode(pepper), { name: "HMAC", hash: "SHA-256" }, false, ["sign"]);
  return hex(new Uint8Array(await crypto.subtle.sign("HMAC", signingKey, derived)));
}

async function matchesOwner(password, verifier, env) {
  if (verifier === null) return matchesSecret(password.trim(), env.PRIVATE_OWNER_DIGEST);
  const stored = /^v1:([a-f0-9]{32}):([a-f0-9]{64})$/u.exec(verifier);
  const candidate = ownerPassword(password);
  if (!stored || !candidate || !idPattern.test(env.PRIVATE_OWNER_PASSWORD_PEPPER ?? "")) return false;
  return sameDigest(await passwordDigest(candidate, stored[1], env.PRIVATE_OWNER_PASSWORD_PEPPER), stored[2]);
}

async function reserveAttempt(request, env) {
  const now = secondsNow();
  const end = (Math.floor(now / attemptWindowSeconds) + 1) * attemptWindowSeconds;
  const address = request.headers.get("CF-Connecting-IP") ?? "unknown";
  const bucket = await sha256(`address:${env.PRIVATE_OWNER_DIGEST}:${address}`);
  const database = env.PRIVATE_DB;
  const [, attempt] = await database.batch([
    database.prepare("DELETE FROM owner_login_attempts WHERE window_end <= ?").bind(now),
    database.prepare(`INSERT INTO owner_login_attempts (bucket, window_end, attempts) VALUES (?, ?, 1)
      ON CONFLICT(bucket) DO UPDATE SET attempts = owner_login_attempts.attempts + 1
      WHERE owner_login_attempts.attempts < ?`).bind(bucket, end, attemptsPerAddress),
  ]);
  return { bucket, retryAfter: attempt.meta.changes === 1 ? 0 : end - now };
}

function cookie(value, seconds) {
  return `${cookieName}=${value}; Path=/; Secure; HttpOnly; SameSite=Lax; Max-Age=${seconds}`;
}

function bearerToken(request) {
  return request.headers.get("Authorization")?.match(/^Bearer ([A-Za-z0-9_-]{43})$/u)?.[1] ?? null;
}

function sessionToken(request, external) {
  if (external) return bearerToken(request);
  const parts = (request.headers.get("Cookie") ?? "").split(";");
  const value = parts.map(part => part.trim()).find(part => part.startsWith(cookieName + "="))?.slice(cookieName.length + 1);
  return secretPattern.test(value ?? "") ? value : null;
}

function sessionHash(token, external) {
  return sha256(external ? `browser:${token}` : token);
}

function secondsNow() {
  return Math.floor(Date.now() / 1000);
}

// Queries to this binding go to the primary D1 database so logout invalidates the token immediately.
async function signedIn(request, database, external) {
  const token = sessionToken(request, external);
  if (!token) return false;
  return Boolean(await database.prepare("SELECT 1 FROM owner_sessions WHERE token_hash = ? AND expires_at > ?")
    .bind(await sessionHash(token, external), secondsNow()).first());
}

async function credentials(request) {
  const length = Number(request.headers.get("Content-Length"));
  if (length < 1 || length > 4096 || !request.headers.get("Content-Type")?.startsWith("application/json")) return null;
  try { return await request.json(); } catch { return null; }
}

async function ownerAction(request, env, url, action, external) {
  if (request.method !== "POST" || (!external && request.headers.get("Origin") !== url.origin)) return fail("forbidden", 403);
  const database = env.PRIVATE_DB;
  const token = sessionToken(request, external);
  if (action === "logout") {
    if (token) await database.prepare("DELETE FROM owner_sessions WHERE token_hash = ?").bind(await sessionHash(token, external)).run();
    return json({ signedIn: false }, 200, external ? {} : { "Set-Cookie": cookie("", 0) });
  }

  const changing = action === "password";
  if (changing && !await signedIn(request, database, external)) return fail("unauthorized", 401);
  if (changing && !idPattern.test(env.PRIVATE_OWNER_PASSWORD_PEPPER ?? "")) return fail("unavailable", 503);
  const data = await credentials(request);
  const expectedEmail = env.PRIVATE_OWNER_EMAIL?.trim().toLowerCase();
  if (typeof data?.password !== "string" || data.password.length > 256
      || (!changing && (!expectedEmail || typeof data.email !== "string" || data.email.trim().toLowerCase() !== expectedEmail))) {
    return fail("invalid-credentials", 401);
  }

  const replacement = changing ? ownerPassword(data.newPassword) : null;
  if (changing && !replacement) return fail("invalid-password", 400);
  const { bucket, retryAfter } = await reserveAttempt(request, env);
  if (retryAfter) return json({ error: "too-many-attempts" }, 429, { "Retry-After": String(retryAfter) });
  const row = await database.prepare("SELECT verifier FROM owner_password WHERE slot = 1").first();
  const verifier = row?.verifier ?? null;
  if (!await matchesOwner(data.password, verifier, env)) return fail("invalid-credentials", 401);

  if (changing) {
    const current = verifier === null ? data.password.trim() : ownerPassword(data.password);
    if (replacement === current) return fail("invalid-password", 400);
    const salt = hex(crypto.getRandomValues(new Uint8Array(16)));
    const digest = await passwordDigest(replacement, salt, env.PRIVATE_OWNER_PASSWORD_PEPPER);
    const updatedVerifier = `v1:${salt}:${digest}`;
    const [saved] = await database.batch([
      database.prepare(`INSERT INTO owner_password (slot, verifier)
        SELECT 1, ? WHERE (SELECT verifier FROM owner_password WHERE slot = 1) IS ?
          AND EXISTS (SELECT 1 FROM owner_sessions WHERE token_hash = ? AND expires_at > ?)
        ON CONFLICT(slot) DO UPDATE SET verifier = excluded.verifier`)
        .bind(updatedVerifier, verifier, await sessionHash(token, external), secondsNow()),
      database.prepare("DELETE FROM owner_sessions WHERE (SELECT verifier FROM owner_password WHERE slot = 1) = ?").bind(updatedVerifier),
      database.prepare("DELETE FROM owner_login_attempts WHERE bucket = ? AND (SELECT verifier FROM owner_password WHERE slot = 1) = ?")
        .bind(bucket, updatedVerifier),
    ]);
    if (saved.meta.changes !== 1) return fail("unauthorized", 401);
    return json({ signedIn: false }, 200, external ? {} : { "Set-Cookie": cookie("", 0) });
  }

  const newToken = btoa(String.fromCharCode(...crypto.getRandomValues(new Uint8Array(32))))
    .replace(/\+/gu, "-").replace(/\//gu, "_").replace(/=+$/u, "");
  const now = secondsNow();
  const changes = [database.prepare("DELETE FROM owner_sessions WHERE expires_at <= ?").bind(now)];
  if (token) changes.push(database.prepare("DELETE FROM owner_sessions WHERE token_hash = ?").bind(await sessionHash(token, external)));
  // Do not issue a session if the verified password was changed while this request was running.
  changes.push(database.prepare(`INSERT INTO owner_sessions (token_hash, expires_at)
    SELECT ?, ? WHERE (SELECT verifier FROM owner_password WHERE slot = 1) IS ?`)
    .bind(await sessionHash(newToken, external), now + (external ? browserSessionSeconds : sessionSeconds), verifier));
  changes.push(database.prepare("DELETE FROM owner_login_attempts WHERE bucket = ? AND (SELECT verifier FROM owner_password WHERE slot = 1) IS ?")
    .bind(bucket, verifier));
  const results = await database.batch(changes);
  if (results.at(-2).meta.changes !== 1) return fail("invalid-credentials", 401);
  if (external) return json({ signedIn: true, token: newToken });
  return json({ signedIn: true }, 200, { "Set-Cookie": cookie(newToken, sessionSeconds) });
}

function activeRelease(database) {
  return database.prepare("SELECT current_id, previous_id FROM private_release WHERE slot = 1").first();
}

function isActive(release, id) {
  return release?.current_id === id || release?.previous_id === id;
}

async function publish(request, env, url, path) {
  const token = bearerToken(request);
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

async function readPrivate(request, env, path, external) {
  const activeSession = await signedIn(request, env.PRIVATE_DB, external);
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

function preflight(request, path) {
  const method = ownerActions.includes(path) ? "POST" : "GET";
  const isPrivateRoute = method === "POST" || ["session", "current"].includes(path) || resourcePattern.test(path);
  const requested = (request.headers.get("Access-Control-Request-Headers") ?? "")
    .split(",").map(header => header.trim().toLowerCase()).filter(Boolean);
  if (!isPrivateRoute || request.headers.get("Access-Control-Request-Method") !== method
      || requested.some(header => header !== "authorization" && header !== "content-type")) {
    return fail("forbidden", 403);
  }
  return new Response(null, { status: 204, headers: {
    "Access-Control-Allow-Methods": method,
    "Access-Control-Allow-Headers": "Authorization, Content-Type",
    "Access-Control-Max-Age": "600",
    Vary: "Origin, Access-Control-Request-Method, Access-Control-Request-Headers",
  } });
}

function legacyPage(url) {
  let path = url.pathname.slice(1);
  if (path === "private" || path === "archive" || /^read\/.+\.m(?:d|arkdown)$/iu.test(path)
      || (/^(?:notes|view)\//u.test(path) && /\/[^/.]+$/u.test(path))) path += ".html";
  if (path === "index.html") path = "";
  const target = new URL(website);
  target.pathname += path;
  target.search = url.search;
  return new Response(null, { status: 302, headers: { Location: target.href, "Cache-Control": "no-store" } });
}

async function handlePrivate(request, env, url, path, external) {
  if (request.method === "OPTIONS") return external ? preflight(request, path) : fail("forbidden", 403);
  if (!env.PRIVATE_DB || !env.PRIVATE_NOTES || !env.PRIVATE_OWNER_EMAIL
      || !idPattern.test(env.PRIVATE_OWNER_DIGEST ?? "")) return fail("unavailable", 503);
  if (path.startsWith("publish/")) {
    if (request.headers.has("Origin")) return fail("forbidden", 403);
    return publish(request, env, url, path.slice("publish/".length));
  }
  if (ownerActions.includes(path)) return ownerAction(request, env, url, path, external);
  if (request.method !== "GET") return fail("method", 405);
  return readPrivate(request, env, path, external);
}

export default {
  async fetch(request, env) {
    const url = new URL(request.url);
    if (!url.pathname.startsWith(prefix)) return env.PRIVATE_API_ONLY === "1" ? legacyPage(url) : env.ASSETS.fetch(request);
    const path = url.pathname.slice(prefix.length);
    const origin = request.headers.get("Origin");
    const webOrigin = env.NOTES_WEB_ORIGIN ?? website.origin;
    const external = origin === webOrigin && origin !== url.origin && !path.startsWith("publish/");
    if (origin && origin !== url.origin && !external) return fail("forbidden", 403);
    let response;
    try {
      response = await handlePrivate(request, env, url, path, external);
    } catch {
      response = fail("unavailable", 503);
    }
    if (external && !(request.method === "OPTIONS" && response.status !== 204)) {
      response.headers.set("Access-Control-Allow-Origin", webOrigin);
    }
    return response;
  },
};
