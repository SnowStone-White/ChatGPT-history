export const configured = true;
export class PrivateAccessDenied extends Error {}
export class InvalidCredentials extends Error {}

const sessionChanges = new EventTarget();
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

async function request(path, body) {
  const options = {
    cache: "no-store",
    credentials: "same-origin",
    redirect: "error",
    signal: AbortSignal.timeout(15_000),
  };
  if (body !== undefined) {
    options.method = "POST";
    options.headers = { "Content-Type": "application/json" };
    options.body = JSON.stringify(body);
  }
  const response = await fetch("/api/private/" + path, options);
  if (response.status === 401 || response.status === 403) {
    if (path === "login" && response.status === 401) throw new InvalidCredentials();
    throw new PrivateAccessDenied();
  }
  if (!response.ok) throw new Error("保密服务暂时不可用。");
  return response.json();
}

export async function hasSignedInUser() {
  return (await request("session")).signedIn === true;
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
  await request("login", { email, password });
  sendSessionChange();
}

export async function signOutOwner() {
  await request("logout", {});
  sendSessionChange();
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
