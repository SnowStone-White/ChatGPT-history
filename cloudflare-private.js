import { cloudflarePrivate, privateApiOrigin } from "./site-config.js?v=cloudflare-api";

export const configured = true;
export class PrivateAccessDenied extends Error {}
export class InvalidCredentials extends Error {}
export class TooManyAttempts extends Error {}
export class InvalidPassword extends Error {}

const sessionChanges = new EventTarget();
const apiOrigin = cloudflarePrivate ? "" : privateApiOrigin;
const tokenKey = "night-notes:cloudflare-session";
const others = typeof BroadcastChannel === "function" ? new BroadcastChannel("night-notes:owner-session") : null;
others?.addEventListener("message", () => sessionChanges.dispatchEvent(new Event("change")));

function sendSessionChange() {
  sessionChanges.dispatchEvent(new Event("change"));
  others?.postMessage("change");
}

export function watchSession(callback) {
  sessionChanges.addEventListener("change", callback);
  return () => sessionChanges.removeEventListener("change", callback);
}

function savedToken() {
  try { return sessionStorage.getItem(tokenKey); } catch { return null; }
}

function forgetToken(token) {
  if (!token || savedToken() !== token) return;
  sessionStorage.removeItem(tokenKey);
  sendSessionChange();
}

async function request(path, body, token = apiOrigin ? savedToken() : null) {
  const headers = new Headers();
  if (token) headers.set("Authorization", `Bearer ${token}`);
  const options = {
    cache: "no-store",
    credentials: apiOrigin ? "omit" : "same-origin",
    headers,
    redirect: "error",
    signal: AbortSignal.timeout(15_000),
  };
  if (body !== undefined) {
    options.method = "POST";
    headers.set("Content-Type", "application/json");
    options.body = JSON.stringify(body);
  }
  const response = await fetch(apiOrigin + "/api/private/" + path, options);
  if (response.status === 429) throw new TooManyAttempts();
  if (path === "password" && response.status === 400) throw new InvalidPassword();
  if (response.status === 401 || response.status === 403) {
    if (response.status === 401 && (path === "login"
      || (path === "password" && (await response.json()).error === "invalid-credentials"))) throw new InvalidCredentials();
    if (response.status === 401) forgetToken(token);
    throw new PrivateAccessDenied();
  }
  if (!response.ok) throw new Error("保密服务暂时不可用。");
  return response.json();
}

export async function hasSignedInUser() {
  const token = apiOrigin ? savedToken() : null;
  if (apiOrigin && !token) return false;
  const signedIn = (await request("session", undefined, token)).signedIn === true;
  if (!signedIn) forgetToken(token);
  return signedIn && (!apiOrigin || savedToken() === token);
}

export function observeSignIn(callback, onError) {
  let sequence = 0;
  const check = () => {
    const current = ++sequence;
    return hasSignedInUser().then(signedIn => {
      if (current === sequence) return callback(signedIn);
    }).catch(error => {
      if (current === sequence) onError?.(error);
    });
  };
  const stop = watchSession(check);
  check();
  return () => { sequence++; stop(); };
}

export async function signIn(email, password) {
  const result = await request("login", { email, password });
  if (apiOrigin) {
    if (typeof result.token !== "string" || !/^[A-Za-z0-9_-]{43}$/u.test(result.token)) throw new Error("登录会话无效。");
    try {
      sessionStorage.setItem(tokenKey, result.token);
    } catch (error) {
      await request("logout", {}, result.token).catch(() => {});
      throw error;
    }
  }
  sendSessionChange();
}

export async function signOutOwner() {
  const token = apiOrigin ? savedToken() : null;
  await request("logout", {}, token);
  if (apiOrigin) forgetToken(token);
  else sendSessionChange();
}

export async function changeOwnerPassword(password, newPassword) {
  const token = apiOrigin ? savedToken() : null;
  await request("password", { password, newPassword }, token);
  if (apiOrigin) forgetToken(token);
  else sendSessionChange();
}

export async function verifyOwnerAccess() {
  if (!await hasSignedInUser()) throw new PrivateAccessDenied();
}

function checkedId(id) {
  if (typeof id !== "string" || !/^[a-f0-9]{64}$/u.test(id)) throw new Error("笔记地址无效。");
  return id;
}

export const readCurrent = () => request("current");
export const readIndex = release => request(`versions/${checkedId(release)}/index`);
export const readNote = (release, id) => request(`versions/${checkedId(release)}/views/${checkedId(id)}`);
export const readItem = (release, id) => request(`versions/${checkedId(release)}/items/${checkedId(id)}`);
