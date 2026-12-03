import { initializeTheme } from "./theme.js";
import { cloudflareAvailable, cloudflarePrivate, firebaseBackup, firebaseFallbackUrl, loadPrivateAuth, rememberSession, showOwnerStatus } from "./private-entry.js?v=owner-password";

initializeTheme();

const title = document.getElementById("privateTitle");
const status = document.getElementById("privateStatus");
const form = document.getElementById("privateLogin");
const credential = document.getElementById("ownerCredential");
const passwordSettings = document.getElementById("ownerPasswordSettings");
const passwordForm = document.getElementById("ownerPasswordForm");
const passwordStatus = document.getElementById("ownerPasswordStatus");
const logout = document.getElementById("privateLogout");
const header = document.querySelector(".private-header");
const content = document.getElementById("privateContent");
const params = new URLSearchParams(location.search);
const format = { markdown: "Markdown", html: "HTML", attachment: "附件" };
const imageMime = { png: "image/png", jpg: "image/jpeg", jpeg: "image/jpeg", gif: "image/gif", webp: "image/webp", avif: "image/avif" };
const assetUrls = new Set();
let generation = 0;

if (cloudflarePrivate) {
  document.getElementById("ownerCredentialLabel").textContent = "Cloudflare 密码";
  document.getElementById("ownerCredentialHint").hidden = false;
  credential.name = "cloudflarePassword";
  credential.setAttribute("aria-describedby", "ownerCredentialHint");
}

if (cloudflareAvailable) {
  const fallback = document.getElementById("privateFallback");
  const url = new URL(firebaseFallbackUrl);
  url.search = location.search;
  if (cloudflarePrivate) url.searchParams.set("auth", "firebase");
  else url.searchParams.delete("auth");
  url.hash = location.hash;
  fallback.href = url.href;
  fallback.hidden = false;
  if (!cloudflarePrivate) fallback.textContent = "返回 Cloudflare 登录";
}

function privateHref(type, id) {
  const query = new URLSearchParams();
  if (type) query.set(type, id);
  if (firebaseBackup) query.set("auth", "firebase");
  return "./private.html" + (query.size ? "?" + query : "");
}

if (header && typeof ResizeObserver === "function") {
  new ResizeObserver(() => {
    document.documentElement.style.setProperty("--private-header-height", `${header.offsetHeight}px`);
  }).observe(header);
}

function clearContent() {
  generation++;
  passwordSettings.hidden = true;
  passwordSettings.open = false;
  passwordForm.reset();
  passwordStatus.textContent = "";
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
    link.href = privateHref(entry.type === "attachment" ? "file" : "note", entry.id);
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
  if (firebaseBackup) {
    for (const anchor of template.content.querySelectorAll('a[href="./private.html"], a[href^="./private.html?"]')) {
      const target = new URL(anchor.getAttribute("href"), location.href);
      target.searchParams.set("auth", "firebase");
      anchor.href = target.href;
    }
  }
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
  link.href = privateHref("file", params.get("note"));
  const chapter = location.hash;
  content.hidden = false;
  if (chapter) {
    try { document.getElementById(decodeURIComponent(chapter.slice(1)))?.scrollIntoView(); } catch {}
  }
  await import("./reader.js?v=chapter-history");
}

async function start() {
  const db = await loadPrivateAuth();
  if (!db.configured) {
    showOwnerStatus("unavailable");
    status.textContent = "站主登录尚未配置。";
    return;
  }

  let canRecheck = false;
  let passwordChanged = false;
  function showLogin() {
    form.hidden = false;
    title.textContent = "站主登录";
    showOwnerStatus("signed-out");
    status.textContent = passwordChanged ? "密码已更新，请用新密码重新登录。" : "私人归档，仅供站主本人查阅。";
  }
  function showAccessError(error) {
    const denied = error instanceof db.PrivateAccessDenied;
    if (cloudflarePrivate && denied) {
      rememberSession(false);
      showLogin();
      status.textContent = "登录已失效，请重新登录。";
      return;
    }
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
    if (!user) {
      showLogin();
      return;
    }
    status.textContent = "正在检查访问权限…";
    let current;
    try {
      if (!cloudflarePrivate) await db.verifyOwnerAccess();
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
    passwordSettings.hidden = !cloudflarePrivate;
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
    } catch (error) {
      if (generation !== request) return;
      if (error instanceof db.PrivateAccessDenied) {
        clearContent();
        canRecheck = false;
        showAccessError(error);
      } else {
        status.textContent = "保密内容暂时无法加载，请刷新后重试。";
      }
    }
  }, () => {
    clearContent();
    canRecheck = false;
    form.hidden = false;
    showOwnerStatus("unavailable");
    status.textContent = "暂时无法检查登录状态，请重试或使用备用入口。";
  });

  async function recheck() {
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
  }
  document.addEventListener("visibilitychange", recheck);
  if (cloudflarePrivate) window.setInterval(recheck, 60_000);

  form.addEventListener("submit", async event => {
    event.preventDefault();
    passwordChanged = false;
    const button = form.querySelector("button");
    button.disabled = true;
    showOwnerStatus("checking");
    status.textContent = "正在验证身份…";
    try {
      await db.signIn(form.elements.email.value.trim(), credential.value);
      form.reset();
    } catch (error) {
      const invalid = cloudflarePrivate ? error instanceof db.InvalidCredentials
        : ["auth/invalid-credential", "auth/invalid-email", "auth/wrong-password", "auth/user-not-found"].includes(error?.code);
      const limited = cloudflarePrivate && error instanceof db.TooManyAttempts;
      showOwnerStatus(invalid || limited ? "signed-out" : "unavailable");
      const invalidMessage = cloudflarePrivate
        ? "请核对邮箱和 Cloudflare 密码。首次设置时请使用原登录码。" : "登录失败，请核对邮箱和密码。";
      const unavailableMessage = cloudflarePrivate
        ? "登录服务暂时无法连接，请重试或使用备用入口。" : "暂时无法连接 Firebase 登录服务，请检查网络后重试。";
      status.textContent = limited ? "尝试次数过多，请在 10 分钟后重试。" : invalid ? invalidMessage : unavailableMessage;
    } finally {
      button.disabled = false;
    }
  });
  if (cloudflarePrivate) passwordForm.addEventListener("submit", async event => {
    event.preventDefault();
    const { currentPassword, newPassword, confirmation } = passwordForm.elements;
    const next = newPassword.value.normalize("NFC");
    const length = [...next].length;
    if (length < 15 || length > 128 || !next.trim()) {
      passwordStatus.textContent = "请输入 15–128 个字符的新密码。";
      newPassword.focus();
      return;
    }
    if (next !== confirmation.value.normalize("NFC")) {
      passwordStatus.textContent = "两次输入的新密码不一致。";
      confirmation.focus();
      return;
    }

    const button = passwordForm.querySelector("button");
    button.disabled = true;
    passwordStatus.textContent = "正在保存新密码…";
    try {
      await db.changeOwnerPassword(currentPassword.value, next);
      passwordChanged = true;
      clearContent();
      canRecheck = false;
      showLogin();
      form.elements.email.focus();
    } catch (error) {
      if (error instanceof db.PrivateAccessDenied) {
        clearContent();
        canRecheck = false;
        showAccessError(error);
      } else if (error instanceof db.InvalidCredentials) {
        passwordStatus.textContent = "当前密码或登录码有误。";
      } else if (error instanceof db.InvalidPassword) {
        passwordStatus.textContent = "请设置与当前密码不同的新密码。";
      } else if (error instanceof db.TooManyAttempts) {
        passwordStatus.textContent = "尝试次数过多，请在 10 分钟后重试。";
      } else {
        passwordStatus.textContent = "暂时无法确认保存结果。请重新登录后检查。";
      }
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
      location.replace(privateHref());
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
