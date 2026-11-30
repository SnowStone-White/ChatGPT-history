export const privateSessionKey = "night-notes:private-session";
const entry = document.querySelector("[data-private-entry]");
const ownerButton = document.querySelector("[data-owner-button]");
const ownerStatus = document.querySelector("[data-owner-status]");
const logout = document.querySelector("[data-owner-logout]") ?? document.getElementById("privateLogout");
const labels = {
  "signed-out": "未登录",
  "checking": "校验中",
  "signed-in": "已登录",
  "denied": "无权限",
  "unavailable": "校验失败",
  "signing-out": "正在退出",
  "signout-failed": "退出失败",
};

let check = 0;
let lastSession;
let authLoaded = false;

function sessionHint() {
  try { return sessionStorage.getItem(privateSessionKey); } catch { return null; }
}

export function rememberSession(active) {
  try {
    if (!active) sessionStorage.removeItem(privateSessionKey);
    else if (!sessionHint()) sessionStorage.setItem(privateSessionKey, crypto.randomUUID?.() ?? "1");
  } catch {}
}

export function showOwnerStatus(state, canSignOut = false) {
  if (ownerStatus && ownerStatus.dataset.ownerStatus !== state) {
    ownerStatus.dataset.ownerStatus = state;
    ownerStatus.textContent = labels[state];
  }
  if (logout) logout.hidden = !canSignOut;
  if (!entry) return;

  const allowed = state === "signed-in";
  const link = entry.querySelector("[data-private-link]");
  entry.querySelector("[data-private-locked]").hidden = allowed;
  entry.querySelector("[data-private-caption]").hidden = allowed;
  link.hidden = !allowed;
  if (allowed) link.href = "./private.html";
  else link.removeAttribute("href");
  if (ownerButton) ownerButton.textContent = allowed ? "保密档案" : "站主登录";
}

async function updateEntry() {
  if (logout?.disabled) return;
  const request = ++check;
  lastSession = sessionHint();
  if (!lastSession) {
    showOwnerStatus("signed-out");
    return;
  }

  showOwnerStatus("checking", Boolean(logout && !logout.hidden));
  let auth;
  let signedIn = false;
  try {
    auth = await import("./firebase-private.js?v=owner-status");
    if (!auth.configured) {
      if (check === request) showOwnerStatus("unavailable");
      return;
    }
    signedIn = await auth.hasSignedInUser();
    if (check !== request) return;
    authLoaded = true;
    if (!signedIn) {
      rememberSession(false);
      showOwnerStatus("signed-out");
      return;
    }

    await auth.verifyOwnerAccess();
    if (check === request && sessionHint() === lastSession) showOwnerStatus("signed-in", true);
  } catch (error) {
    if (check !== request) return;
    showOwnerStatus(auth && error instanceof auth.PrivateAccessDenied ? "denied" : "unavailable", signedIn);
  }
}

if (entry) {
  window.addEventListener("pageshow", event => {
    // A restored document can retain the Firebase client from the previous sign-in.
    if (event.persisted && authLoaded && sessionHint() && sessionHint() !== lastSession) {
      location.reload();
      return;
    }
    updateEntry();
  });
  window.addEventListener("pagehide", () => { check++; });
  document.addEventListener("visibilitychange", () => {
    if (!document.hidden) updateEntry();
  });

  logout?.addEventListener("click", async () => {
    logout.disabled = true;
    check++;
    showOwnerStatus("signing-out", true);
    try {
      const auth = await import("./firebase-private.js?v=owner-status");
      await auth.signOutOwner();
      rememberSession(false);
      showOwnerStatus("signed-out");
      ownerButton?.focus();
    } catch {
      showOwnerStatus("signout-failed", true);
    } finally {
      logout.disabled = false;
    }
  });
}
