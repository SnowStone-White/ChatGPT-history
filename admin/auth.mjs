import { decodeBase64Url, encodeBase64Url, getGitHubIdentity } from "./github.mjs";
import { OWNER_ID } from "./notebook-paths.mjs";

const SESSION_COOKIE = "__Host-notebook-session";
const FLOW_COOKIE = "__Host-notebook-oauth";
const SESSION_SECONDS = 8 * 60 * 60;
const FLOW_SECONDS = 600;
const encoder = new TextEncoder();
const decoder = new TextDecoder();
const ALPHANUMERIC_TOKEN = /^[A-Za-z0-9_-]{43}$/u;

export function configured(env, origin) {
  return env.ADMIN_ORIGIN === origin
    && typeof env.SESSION_SECRET === "string" && encoder.encode(env.SESSION_SECRET).length >= 32
    && /^[A-Za-z0-9_.-]{1,128}$/u.test(env.GITHUB_APP_CLIENT_ID ?? "")
    && typeof env.GITHUB_APP_CLIENT_SECRET === "string" && env.GITHUB_APP_CLIENT_SECRET.length > 0
    && /^\d+$/u.test(env.GITHUB_INSTALLATION_ID ?? "")
    && typeof env.GITHUB_APP_PRIVATE_KEY === "string" && env.GITHUB_APP_PRIVATE_KEY.length > 0;
}

function cookie(name, value, seconds) {
  return name + "=" + value + "; Path=/; HttpOnly; Secure; SameSite=Lax; Max-Age=" + seconds;
}

function getCookie(request, name) {
  const value = request.headers.get("Cookie");
  if (!value) return "";
  const prefix = name + "=";
  return value.split(";").map(part => part.trim()).find(part => part.startsWith(prefix))?.slice(prefix.length) ?? "";
}

function randomToken() {
  return encodeBase64Url(crypto.getRandomValues(new Uint8Array(32)));
}

async function sessionKey(env) {
  return crypto.subtle.importKey("raw", encoder.encode(env.SESSION_SECRET),
    { name: "HMAC", hash: "SHA-256" }, false, ["sign", "verify"]);
}

async function newSession(env) {
  const expiry = Math.floor(Date.now() / 1000) + SESSION_SECONDS;
  const claim = encodeBase64Url(encoder.encode(JSON.stringify([OWNER_ID, expiry])));
  const signature = encodeBase64Url(new Uint8Array(await crypto.subtle.sign("HMAC", await sessionKey(env),
    encoder.encode(claim))));
  return cookie(SESSION_COOKIE, claim + "." + signature, SESSION_SECONDS);
}

export async function signedIn(request, env) {
  const value = getCookie(request, SESSION_COOKIE);
  if (value.length > 200 || !/^[A-Za-z0-9_-]+\.[A-Za-z0-9_-]+$/u.test(value)) return false;

  const [claim, signature] = value.split(".");
  try {
    if (!await crypto.subtle.verify("HMAC", await sessionKey(env), decodeBase64Url(signature), encoder.encode(claim))) {
      return false;
    }
    const [id, expiry] = JSON.parse(decoder.decode(decodeBase64Url(claim)));
    return id === OWNER_ID && Number.isInteger(expiry) && expiry > Math.floor(Date.now() / 1000);
  } catch {
    return false;
  }
}

function redirect(location, cookies = []) {
  const headers = new Headers({ Location: location, "Cache-Control": "no-store" });
  for (const value of cookies) headers.append("Set-Cookie", value);
  return new Response(null, { status: 302, headers });
}

export async function beginLogin(env) {
  const state = randomToken();
  const verifier = randomToken();
  const digest = new Uint8Array(await crypto.subtle.digest("SHA-256", encoder.encode(verifier)));
  const authorization = new URL("https://github.com/login/oauth/authorize");
  authorization.search = new URLSearchParams({
    client_id: env.GITHUB_APP_CLIENT_ID,
    redirect_uri: env.ADMIN_ORIGIN + "/auth/callback",
    state,
    code_challenge: encodeBase64Url(digest),
    code_challenge_method: "S256",
  });
  return redirect(authorization.href, [cookie(FLOW_COOKIE, state + "." + verifier, FLOW_SECONDS)]);
}

export async function finishLogin(request, env, url) {
  const clearFlow = cookie(FLOW_COOKIE, "", 0);
  const [state, verifier] = getCookie(request, FLOW_COOKIE).split(".");
  const code = url.searchParams.get("code");
  if (url.searchParams.has("error") || !code || code.length > 200
      || !ALPHANUMERIC_TOKEN.test(state ?? "") || !ALPHANUMERIC_TOKEN.test(verifier ?? "")
      || url.searchParams.get("state") !== state) {
    return redirect("/?auth=failed", [clearFlow]);
  }

  try {
    const exchange = await fetch("https://github.com/login/oauth/access_token", {
      method: "POST", redirect: "error", signal: AbortSignal.timeout(15_000),
      headers: { Accept: "application/json", "Content-Type": "application/x-www-form-urlencoded" },
      body: new URLSearchParams({
        client_id: env.GITHUB_APP_CLIENT_ID, client_secret: env.GITHUB_APP_CLIENT_SECRET,
        redirect_uri: env.ADMIN_ORIGIN + "/auth/callback", code, code_verifier: verifier,
      }),
    });
    const token = exchange.ok ? (await exchange.json()).access_token : undefined;
    if (typeof token !== "string" || !token) return redirect("/?auth=failed", [clearFlow]);

    const identity = await getGitHubIdentity(token);
    if (identity.id !== OWNER_ID) return redirect("/?auth=denied", [clearFlow]);
    return redirect("/", [clearFlow, await newSession(env)]);
  } catch {
    return redirect("/?auth=failed", [clearFlow]);
  }
}

export function logoutCookies() {
  return [cookie(SESSION_COOKIE, "", 0), cookie(FLOW_COOKIE, "", 0)];
}
