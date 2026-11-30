export const privateSessionKey = "night-notes:private-session";
const entry = document.querySelector("[data-private-entry]");

async function updateEntry() {
  const locked = entry.querySelector("[data-private-locked]");
  const link = entry.querySelector("[data-private-link]");
  const caption = entry.querySelector("[data-private-caption]");
  locked.hidden = false;
  link.removeAttribute("href");
  link.hidden = true;
  caption.hidden = false;
  try {
    if (sessionStorage.getItem(privateSessionKey) !== "1") return;
    const auth = await import("./firebase-private.js?v=private-library");
    if (!auth.configured) return;
    await auth.readCurrent();
    locked.hidden = true;
    link.href = "./private.html";
    link.hidden = false;
    caption.hidden = true;
  } catch {}
}

if (entry) window.addEventListener("pageshow", updateEntry);
