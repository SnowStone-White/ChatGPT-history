export const privateSessionKey = "night-notes:private-session";
const entry = document.querySelector("[data-private-entry]");
const ownerButton = document.querySelector("[data-owner-button]");
let check = 0;

async function updateEntry() {
  const request = ++check;
  const locked = entry.querySelector("[data-private-locked]");
  const link = entry.querySelector("[data-private-link]");
  const caption = entry.querySelector("[data-private-caption]");
  locked.hidden = false;
  link.removeAttribute("href");
  link.hidden = true;
  caption.hidden = false;
  if (ownerButton) ownerButton.textContent = "站主登录";
  try {
    if (sessionStorage.getItem(privateSessionKey) !== "1") return;
    const auth = await import("./firebase-private.js?v=owner-access");
    if (!auth.configured) return;
    await auth.verifyOwnerAccess();
    if (check !== request || sessionStorage.getItem(privateSessionKey) !== "1") return;
    locked.hidden = true;
    link.href = "./private.html";
    link.hidden = false;
    caption.hidden = true;
    if (ownerButton) ownerButton.textContent = "保密档案";
  } catch {}
}

if (entry) {
  window.addEventListener("pageshow", updateEntry);
  window.addEventListener("pagehide", () => { check++; });
}
