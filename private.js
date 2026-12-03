import { initializeTheme } from "./theme.js";
import { cloudflareAvailable, cloudflarePrivate, firebaseBackup, firebaseFallbackUrl, loadPrivateAuth, rememberSession, showOwnerStatus } from "./private-entry.js?v=owner-password";

initializeTheme();

const main = document.getElementById("privateMain");
const title = document.getElementById("privateTitle");
const status = document.getElementById("privateStatus");
const form = document.getElementById("privateLogin");
const credential = document.getElementById("ownerCredential");
const reveal = document.getElementById("privateReveal");
const back = document.getElementById("privateBack");
const passwordSettings = document.getElementById("ownerPasswordSettings");
const passwordForm = document.getElementById("ownerPasswordForm");
const passwordStatus = document.getElementById("ownerPasswordStatus");
const logout = document.getElementById("privateLogout");
const header = document.querySelector(".private-header-shell");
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
  if (!cloudflarePrivate) document.getElementById("privateFallbackLabel").textContent = "返回 Cloudflare 登录";
}

function privateHref(type, id) {
  const query = new URLSearchParams();
  if (type) query.set(type, id);
  if (firebaseBackup) query.set("auth", "firebase");
  return "./private.html" + (query.size ? "?" + query : "");
}

back.href = privateHref();
document.getElementById("privateNav").href = back.href;

function showView(view) {
  main.dataset.privateView = view;
  title.textContent = view === "access" ? "站主登录" : "私密档案";
  back.hidden = view !== "detail";
}

function showMessage(message, tone = "neutral") {
  status.textContent = message;
  status.dataset.tone = tone;
}

function revealCredential(visible) {
  credential.type = visible ? "text" : "password";
  reveal.textContent = visible ? "隐藏" : "显示";
  reveal.setAttribute("aria-label", visible ? "隐藏密码" : "显示密码");
}

reveal.addEventListener("click", () => revealCredential(credential.type === "password"));

if (header && typeof ResizeObserver === "function") {
  new ResizeObserver(() => {
    document.documentElement.style.setProperty("--private-header-height", `${header.offsetHeight}px`);
  }).observe(header);
}

function clearContent() {
  generation++;
  revealCredential(false);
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
  const entries = index?.entries ?? [];
  if (!entries.length) {
    showMessage("档案暂时为空。");
    return;
  }

  const template = document.getElementById("privateIndexTemplate").content.cloneNode(true);
  const search = template.querySelector('input[type="search"]');
  const category = template.querySelector("select");
  const library = template.querySelector(".private-groups");
  const results = template.querySelector(".private-filter-count");
  const groups = new Map();
  for (const entry of entries) {
    const folder = entry.folder || "未分类";
    if (!groups.has(folder)) {
      const section = node("section", "", library);
      section.className = "private-group";
      const heading = node("h2", folder, section);
      heading.className = "private-group-title";
      const count = node("span", "", heading);
      count.className = "private-group-count";
      const list = node("ul", "", section);
      groups.set(folder, { section, list, count, rows: [] });
      node("option", folder, category).value = folder;
    }
    const group = groups.get(folder);
    const row = node("li", "", group.list);
    const link = node("a", "", row);
    link.className = "private-note-link";
    link.href = privateHref(entry.type === "attachment" ? "file" : "note", entry.id);
    const type = format[entry.type] || "文件";
    const badge = node("span", type, link);
    badge.className = "private-note-type";
    badge.dataset.type = entry.type;
    node("span", entry.title, link).className = "private-note-title";
    const arrow = node("span", "→", link);
    arrow.className = "private-note-arrow";
    arrow.setAttribute("aria-hidden", "true");
    group.rows.push({ row, searchText: `${entry.title} ${folder} ${type}`.toLowerCase() });
  }

  function filter() {
    const query = search.value.trim().toLowerCase();
    const terms = query ? query.split(/\s+/u) : [];
    let matches = 0;
    for (const [folder, group] of groups) {
      const inCategory = !category.value || category.value === folder;
      let count = 0;
      for (const { row, searchText } of group.rows) {
        row.hidden = !inCategory || !terms.every(term => searchText.includes(term));
        if (!row.hidden) count++;
      }
      group.section.hidden = !count;
      group.count.textContent = `${count} 项`;
      matches += count;
    }
    results.textContent = matches ? (query || category.value ? `找到 ${matches} 项` : "") : "没有符合条件的条目。";
    results.classList.toggle("private-empty", !matches);
    library.hidden = !matches;
  }

  category.closest(".private-category").hidden = groups.size < 2;
  search.addEventListener("input", filter);
  category.addEventListener("change", filter);
  filter();
  const attachments = entries.filter(entry => entry.type === "attachment").length;
  const summary = [`${entries.length - attachments} 篇笔记`, attachments && `${attachments} 个附件`, `${groups.size} 个分类`];
  showMessage(summary.filter(Boolean).join(" · "));
  content.className = "private-index";
  content.append(template);
  content.hidden = false;
}

function showAttachment(item) {
  content.className = "private-file";
  node("p", "私密附件", content).className = "private-file-type";
  node("h1", item.name, content);
  const link = node("a", "下载附件", content);
  link.className = "owner-button";
  link.download = item.name;
  link.href = objectUrl(item);
  content.hidden = false;
}

function objectUrl(entry, type = "application/octet-stream") {
  const bytes = Uint8Array.from(atob(entry.bytes), char => char.charCodeAt(0));
  const url = URL.createObjectURL(new Blob([bytes], { type }));
  assetUrls.add(url);
  return url;
}

async function showNote(markup, loadItem, request) {
  content.className = "private-reading";
  const template = document.createElement("template");
  template.innerHTML = markup;
  template.content.querySelector('.note-masthead > a[href="./private.html"]')?.remove();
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
  const metadata = template.content.querySelector(".note-metadata");
  if (metadata) {
    const link = node("a", "下载原文件", metadata);
    link.className = "private-note-download";
    link.href = privateHref("file", params.get("note"));
  }
  content.append(template.content);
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
    showMessage("站主登录尚未配置。", "warning");
    return;
  }

  let canRecheck = false;
  let passwordChanged = false;
  function showLogin() {
    showView("access");
    form.hidden = false;
    showOwnerStatus("signed-out");
    if (passwordChanged) showMessage("密码已更新，请用新密码重新登录。", "success");
    else showMessage("登录后查看私密笔记和附件。");
  }
  function showAccessError(error) {
    const denied = error instanceof db.PrivateAccessDenied;
    showView("access");
    if (cloudflarePrivate && denied) {
      rememberSession(false);
      showLogin();
      showMessage("登录已失效，请重新登录。", "warning");
      return;
    }
    showOwnerStatus(denied ? "denied" : "unavailable", true);
    showMessage(denied
      ? "此账号没有保密笔记的访问权限。"
      : "暂时无法验证访问权限，请检查网络后刷新。", "warning");
  }

  db.observeSignIn(async user => {
    clearContent();
    canRecheck = false;
    rememberSession(Boolean(user));
    const request = generation;
    form.hidden = Boolean(user);
    showOwnerStatus(user ? "checking" : "signed-out", Boolean(user));
    if (!user) {
      showLogin();
      return;
    }
    showMessage("正在检查访问权限…");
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
    const noteId = params.get("note");
    const fileId = params.get("file");
    const detail = Boolean(noteId || fileId) && Boolean(current?.id);
    showView(detail ? "detail" : "library");
    canRecheck = true;
    showOwnerStatus("signed-in", true);
    passwordSettings.hidden = !cloudflarePrivate || detail;
    if (!current?.id) {
      showMessage("档案暂时为空。");
      return;
    }

    showMessage(detail ? "正在读取私密内容…" : "正在读取私密档案…");
    const loadItem = (id) => db.readItem(current.id, id);
    try {
      const value = noteId ? await db.readNote(current.id, noteId)
        : fileId ? await loadItem(fileId) : await db.readIndex(current.id);
      if (generation !== request) return;
      if (!value) {
        showMessage("未找到这份私密内容。", "warning");
        return;
      }
      showMessage("");
      if (noteId && typeof value === "string") {
        await showNote(value, loadItem, request);
      } else if (fileId && value.bytes) {
        showAttachment(value);
      } else if (!noteId && !fileId) {
        showIndex(value);
      }
    } catch (error) {
      if (generation !== request) return;
      if (error instanceof db.PrivateAccessDenied) {
        clearContent();
        canRecheck = false;
        showAccessError(error);
      } else {
        showMessage("私密内容暂时无法加载，请刷新后重试。", "warning");
      }
    }
  }, () => {
    clearContent();
    canRecheck = false;
    showView("access");
    form.hidden = false;
    showOwnerStatus("unavailable");
    showMessage("暂时无法检查登录状态，请重试或使用备用入口。", "warning");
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
    revealCredential(false);
    const button = form.querySelector("button");
    button.disabled = true;
    showOwnerStatus("checking");
    showMessage("正在验证身份…");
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
      showMessage(limited ? "尝试次数过多，请在 10 分钟后重试。" : invalid ? invalidMessage : unavailableMessage, "warning");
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
      showMessage("退出未完成，请重试。", "warning");
      logout.disabled = false;
    }
  });
}

window.addEventListener("pagehide", clearContent);
window.addEventListener("pageshow", event => { if (event.persisted) location.reload(); });
start().catch(() => {
  showOwnerStatus("unavailable");
  showMessage("登录服务暂时无法加载。", "warning");
});
