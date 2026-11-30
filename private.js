import { initializeTheme } from "./theme.js";
import { rememberSession, showOwnerStatus } from "./private-entry.js?v=owner-status";

initializeTheme();

const title = document.getElementById("privateTitle");
const status = document.getElementById("privateStatus");
const form = document.getElementById("privateLogin");
const logout = document.getElementById("privateLogout");
const header = document.querySelector(".private-header");
const content = document.getElementById("privateContent");
const params = new URLSearchParams(location.search);
const format = { markdown: "Markdown", html: "HTML", attachment: "附件" };
const imageMime = { png: "image/png", jpg: "image/jpeg", jpeg: "image/jpeg", gif: "image/gif", webp: "image/webp", avif: "image/avif" };
const assetUrls = new Set();
let generation = 0;

if (header && typeof ResizeObserver === "function") {
  new ResizeObserver(() => {
    document.documentElement.style.setProperty("--private-header-height", `${header.offsetHeight}px`);
  }).observe(header);
}

function clearContent() {
  generation++;
  content.hidden = true;
  content.replaceChildren();
  for (const url of assetUrls) URL.revokeObjectURL(url);
  assetUrls.clear();
}

function node(tag, text, parent) {
  const element = document.createElement(tag);
  element.textContent = text;
  parent.append(element);
  return element;
}

function showIndex(index) {
  content.className = "private-panel";
  const groups = new Map();
  for (const entry of index?.entries ?? []) {
    const folder = entry.folder || "未分类";
    if (!groups.has(folder)) {
      node("h2", folder, content);
      groups.set(folder, node("ul", "", content));
    }
    const row = node("li", "", groups.get(folder));
    const link = node("a", entry.title, row);
    link.href = "./private.html?" + (entry.type === "attachment" ? "file=" : "note=") + encodeURIComponent(entry.id);
    node("small", format[entry.type], row);
  }
}

function objectUrl(entry, type = "application/octet-stream") {
  const bytes = Uint8Array.from(atob(entry.bytes), char => char.charCodeAt(0));
  const url = URL.createObjectURL(new Blob([bytes], { type }));
  assetUrls.add(url);
  return url;
}

async function showNote(markup, loadItem, request) {
  content.className = "";
  const template = document.createElement("template");
  template.innerHTML = markup;
  const images = Array.from(template.content.querySelectorAll('img[src^="about:blank#private-image-"]'));
  await Promise.all(images.map(async image => {
    const id = image.getAttribute("src").slice("about:blank#private-image-".length);
    const item = await loadItem(id).catch(() => null);
    if (generation !== request || !item?.bytes) return;
    const mime = imageMime[item.name.split(".").at(-1).toLowerCase()];
    if (mime) image.src = objectUrl(item, mime);
  }));
  if (generation !== request) return;
  content.append(template.content);
  const link = node("a", "下载原文件", content.querySelector(".note-metadata"));
  link.className = "note-source";
  link.href = "./private.html?file=" + encodeURIComponent(params.get("note"));
  const chapter = location.hash;
  content.hidden = false;
  if (chapter) {
    try { document.getElementById(decodeURIComponent(chapter.slice(1)))?.scrollIntoView(); } catch {}
  }
  await import("./reader.js?v=chapter-history");
}

async function start() {
  const db = await import("./firebase-private.js?v=owner-status");
  if (!db.configured) {
    showOwnerStatus("unavailable");
    status.textContent = "站主登录尚未配置。";
    return;
  }

  let canRecheck = false;
  function showAccessError(error) {
    const denied = error instanceof db.PrivateAccessDenied;
    showOwnerStatus(denied ? "denied" : "unavailable", true);
    status.textContent = denied
      ? "此账号没有保密笔记的访问权限。"
      : "暂时无法验证访问权限，请检查网络后刷新。";
  }

  db.observeSignIn(async user => {
    clearContent();
    canRecheck = false;
    rememberSession(Boolean(user));
    const request = generation;
    form.hidden = Boolean(user);
    showOwnerStatus(user ? "checking" : "signed-out", Boolean(user));
    title.textContent = "站主登录";
    status.textContent = user ? "正在检查访问权限…" : "私人归档，仅供站主本人查阅。";
    if (!user) return;
    let current;
    try {
      await db.verifyOwnerAccess();
      if (generation !== request) return;
      current = await db.readCurrent();
    } catch (error) {
      if (generation === request) showAccessError(error);
      return;
    }
    if (generation !== request) return;
    title.textContent = "保密笔记";
    canRecheck = true;
    showOwnerStatus("signed-in", true);
    if (!current?.id) {
      status.textContent = "已验证身份。保密档案暂时为空。";
      return;
    }

    const noteId = params.get("note");
    const fileId = params.get("file");
    const loadItem = (id) => db.readItem(current.id, id);
    try {
      const value = noteId ? await db.readNote(current.id, noteId)
        : fileId ? await loadItem(fileId) : await db.readIndex(current.id);
      if (generation !== request) return;
      if (!value) {
        status.textContent = "未找到这份保密笔记。";
        return;
      }
      status.textContent = "";
      if (noteId && typeof value === "string") {
        await showNote(value, loadItem, request);
      } else if (fileId && value.bytes) {
        content.className = "private-panel";
        const link = node("a", "下载 " + value.name, content);
        link.download = value.name;
        link.href = objectUrl(value);
        content.hidden = false;
      } else if (!noteId && !fileId) {
        showIndex(value);
        if (!content.childElementCount) status.textContent = "已验证身份。保密档案暂时为空。";
        content.hidden = !content.childElementCount;
      }
    } catch {
      if (generation === request) status.textContent = "保密内容暂时无法加载，请刷新后重试。";
    }
  });

  document.addEventListener("visibilitychange", async () => {
    if (document.hidden || !canRecheck || logout.disabled) return;
    canRecheck = false;
    const request = generation;
    showOwnerStatus("checking", true);
    try {
      await db.verifyOwnerAccess();
      if (generation !== request) return;
      canRecheck = true;
      showOwnerStatus("signed-in", true);
    } catch (error) {
      if (generation !== request) return;
      clearContent();
      showAccessError(error);
    }
  });

  form.addEventListener("submit", async event => {
    event.preventDefault();
    const button = form.querySelector("button");
    button.disabled = true;
    showOwnerStatus("checking");
    status.textContent = "正在验证身份…";
    try {
      await db.signIn(form.elements.email.value.trim(), form.elements.password.value);
      form.reset();
    } catch {
      showOwnerStatus("signed-out");
      status.textContent = "登录失败，请核对邮箱和密码。";
    } finally {
      button.disabled = false;
    }
  });
  logout.addEventListener("click", async () => {
    clearContent();
    canRecheck = false;
    rememberSession(false);
    logout.disabled = true;
    showOwnerStatus("signing-out", true);
    try {
      await db.signOutOwner();
      location.replace("./private.html");
    } catch {
      rememberSession(true);
      showOwnerStatus("signout-failed", true);
      status.textContent = "退出未完成，请重试。";
      logout.disabled = false;
    }
  });
}

window.addEventListener("pagehide", clearContent);
window.addEventListener("pageshow", event => { if (event.persisted) location.reload(); });
start().catch(() => {
  showOwnerStatus("unavailable");
  status.textContent = "登录服务暂时无法加载。";
});
