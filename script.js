import { createReleaseSync, VERSION_CHECK_INTERVAL } from "./release-sync.js";

const owner = "SnowStone-White";
const repo = "ChatGPT-history";
const fallbackBranch = "main";

const DIR_PATH_KEY = `repo-index-dir-path::${owner}/${repo}`;
const THEME_KEY = "repo-index-theme-mode";

const repoInfoEl = document.getElementById("repoInfo");
const branchInfoEl = document.getElementById("branchInfo");
const countInfoEl = document.getElementById("countInfo");
const cacheInfoEl = document.getElementById("cacheInfo");
const updateInfoEl = document.getElementById("updateInfo");
const versionInfoEl = document.getElementById("versionInfo");

const contentAreaEl = document.getElementById("contentArea");
const directoryAreaEl = document.getElementById("directoryArea");
const breadcrumbBarEl = document.getElementById("breadcrumbBar");
const goRootBtnEl = document.getElementById("goRootBtn");
const goParentBtnEl = document.getElementById("goParentBtn");

const searchInputEl = document.getElementById("searchInput");
const sortSelectEl = document.getElementById("sortSelect");
const typeFilterEl = document.getElementById("typeFilter");
const refreshBtnEl = document.getElementById("refreshBtn");
const themeSelectEl = document.getElementById("themeSelect");

const syncStatusEl = document.getElementById("syncStatus");
const pushStatusEl = document.getElementById("pushStatus");

let allFiles = [];
let currentDirPath = "";

function escapeHtml(str) {
  return String(str).replace(/[&<>"']/g, (s) => ({
    "&": "&amp;",
    "<": "&lt;",
    ">": "&gt;",
    '"': "&quot;",
    "'": "&#39;"
  }[s]));
}

function formatBytes(bytes) {
  const n = Number(bytes || 0);
  if (n < 1024) return `${n} B`;
  if (n < 1024 * 1024) return `${(n / 1024).toFixed(1)} KB`;
  if (n < 1024 * 1024 * 1024) return `${(n / 1024 / 1024).toFixed(1)} MB`;
  return `${(n / 1024 / 1024 / 1024).toFixed(1)} GB`;
}

function formatDate(dateStr) {
  if (!dateStr) return "-";
  const d = new Date(dateStr);
  if (Number.isNaN(d.getTime())) return "-";
  return d.toLocaleString("zh-CN", { hour12: false });
}

function getExtension(path) {
  const name = path.split("/").pop() || "";
  const idx = name.lastIndexOf(".");
  return idx >= 0 ? name.slice(idx + 1).toLowerCase() : "";
}

function getGroupLabel(type) {
  const map = {
    html: "🌐 HTML 页面",
    pdf: "📕 PDF 文档",
    image: "🖼️ 图片文件",
    text: "📄 文本 / Markdown / JSON",
    code: "💻 代码 / 脚本",
    archive: "🗜️ 压缩包",
    other: "📦 其他文件"
  };
  return map[type] || "📦 其他文件";
}

function getIcon(type) {
  const map = {
    html: "🌐",
    pdf: "📕",
    image: "🖼️",
    text: "📄",
    code: "💻",
    archive: "🗜️",
    other: "📦"
  };
  return map[type] || "📦";
}

function toPagesUrl(path) {
  const base = location.pathname.endsWith("/")
    ? location.pathname
    : location.pathname.replace(/\/[^/]*$/, "/");
  return base + path.split("/").map(encodeURIComponent).join("/");
}

function getAutoThemeByTime() {
  const hour = new Date().getHours();
  return (hour >= 19 || hour < 7) ? "dark" : "light";
}

function applyTheme(mode) {
  const actualTheme = mode === "auto" ? getAutoThemeByTime() : mode;
  document.documentElement.setAttribute("data-theme", actualTheme);
}

function initTheme() {
  let savedMode = "auto";
  try {
    savedMode = localStorage.getItem(THEME_KEY) || "auto";
  } catch {}
  themeSelectEl.value = savedMode;
  applyTheme(savedMode);
}

function bindThemeEvents() {
  themeSelectEl.addEventListener("change", () => {
    const mode = themeSelectEl.value;
    try { localStorage.setItem(THEME_KEY, mode); } catch {}
    applyTheme(mode);
  });
}

function saveDirPath(path) {
  currentDirPath = path;
  try {
    localStorage.setItem(DIR_PATH_KEY, path);
  } catch {}
}

function loadDirPath() {
  try {
    return localStorage.getItem(DIR_PATH_KEY) || "";
  } catch {
    return "";
  }
}

function filterFiles(files) {
  const keyword = searchInputEl.value.trim().toLowerCase();
  const type = typeFilterEl.value;

  return files.filter((file) => {
    const matchedKeyword = !keyword || [
      file.path,
      file.browsePath,
      file.name,
      getExtension(file.path),
      getGroupLabel(file.type)
    ].join(" ").toLowerCase().includes(keyword);

    const matchedType = type === "all" || file.type === type;
    return matchedKeyword && matchedType;
  });
}

function sortFiles(files) {
  const mode = sortSelectEl.value;
  const list = [...files];

  if (mode === "name-asc") {
    list.sort((a, b) => a.path.localeCompare(b.path, "zh-CN"));
  } else if (mode === "time-asc") {
    list.sort((a, b) => {
      const ta = a.lastModified ? new Date(a.lastModified).getTime() : Number.MAX_SAFE_INTEGER;
      const tb = b.lastModified ? new Date(b.lastModified).getTime() : Number.MAX_SAFE_INTEGER;
      if (ta !== tb) return ta - tb;
      return a.path.localeCompare(b.path, "zh-CN");
    });
  } else {
    list.sort((a, b) => {
      const ta = a.lastModified ? new Date(a.lastModified).getTime() : -1;
      const tb = b.lastModified ? new Date(b.lastModified).getTime() : -1;
      if (ta !== tb) return tb - ta;
      return a.path.localeCompare(b.path, "zh-CN");
    });
  }

  return list;
}

function groupFilesByType(files) {
  const groups = new Map();
  for (const file of files) {
    if (!groups.has(file.type)) groups.set(file.type, []);
    groups.get(file.type).push(file);
  }
  const preferredOrder = ["html", "pdf", "image", "text", "code", "archive", "other"];
  return [...groups.entries()].sort((a, b) => preferredOrder.indexOf(a[0]) - preferredOrder.indexOf(b[0]));
}

function renderTypeGroups(files) {
  const filtered = filterFiles(files);
  const sorted = sortFiles(filtered);
  const grouped = groupFilesByType(sorted);

  countInfoEl.textContent = String(filtered.length);

  if (filtered.length === 0) {
    contentAreaEl.innerHTML = `<div class="empty">没有匹配到文件。</div>`;
    return;
  }

  let html = "";
  for (const [type, items] of grouped) {
    html += `
      <section class="group">
        <div class="group-header">
          <h2 class="group-title">${getGroupLabel(type)}</h2>
          <div class="group-count">${items.length} 个文件</div>
        </div>
        <ul class="file-list">
          ${items.map((file) => `
            <li class="file-item">
              <div class="file-icon">${getIcon(file.type)}</div>
              <div class="file-main">
                <a class="file-link" href="${toPagesUrl(file.viewPath)}" target="_blank" rel="noopener noreferrer">
                  ${escapeHtml(file.name)}
                </a>
                <div class="file-path">${escapeHtml(file.browsePath)}</div>
              </div>
              <div class="file-meta">
                <div class="meta-line">${formatBytes(file.size)}</div>
                <div class="meta-line">${formatDate(file.lastModified)}</div>
              </div>
            </li>
          `).join("")}
        </ul>
      </section>
    `;
  }

  contentAreaEl.innerHTML = html;
}

function buildDirectoryView(files, dirPath) {
  const prefix = dirPath ? `${dirPath}/` : "";
  const dirs = new Map();
  const directFiles = [];

  for (const file of filterFiles(files)) {
    if (!file.browsePath.startsWith(prefix)) continue;
    const localPath = file.browsePath.slice(prefix.length);
    const slash = localPath.indexOf("/");
    if (slash === -1) {
      directFiles.push(file);
      continue;
    }
    const name = localPath.slice(0, slash);
    if (!dirs.has(name)) dirs.set(name, { name, fullPath: prefix + name, count: 0 });
    dirs.get(name).count += 1;
  }

  const dirList = [...dirs.values()].sort((a, b) => a.name.localeCompare(b.name, "zh-CN"));
  return { dirList, fileList: sortFiles(directFiles) };
}

function renderBreadcrumb(path) {
  const parts = path ? path.split("/") : [];
  let html = `
    <span class="breadcrumb-item">
      ${parts.length === 0
        ? `<span class="breadcrumb-current">根目录</span>`
        : `<button class="breadcrumb-link" data-dir-nav="">根目录</button>`}
    </span>
  `;

  let acc = "";
  for (let i = 0; i < parts.length; i++) {
    acc = acc ? `${acc}/${parts[i]}` : parts[i];
    const isLast = i === parts.length - 1;
    html += `
      <span class="breadcrumb-sep">/</span>
      <span class="breadcrumb-item">
        ${isLast
          ? `<span class="breadcrumb-current">${escapeHtml(parts[i])}</span>`
          : `<button class="breadcrumb-link" data-dir-nav="${escapeHtml(acc)}">${escapeHtml(parts[i])}</button>`}
      </span>
    `;
  }

  breadcrumbBarEl.innerHTML = html;

  breadcrumbBarEl.querySelectorAll("[data-dir-nav]").forEach((el) => {
    el.addEventListener("click", () => {
      const path = el.getAttribute("data-dir-nav") || "";
      saveDirPath(path);
      renderDirectoryModule(allFiles);
    });
  });
}

function renderDirectoryModule(files) {
  renderBreadcrumb(currentDirPath);

  const { dirList, fileList } = buildDirectoryView(files, currentDirPath);

  if (dirList.length === 0 && fileList.length === 0) {
    directoryAreaEl.innerHTML = `<div class="empty">当前目录下没有匹配内容。</div>`;
    return;
  }

  let html = "";

  if (dirList.length > 0) {
    html += `<div class="dir-grid">`;
    html += dirList.map((dir) => `
      <div class="dir-item">
        <button class="dir-item-button" data-open-dir="${escapeHtml(dir.fullPath || dir.name)}">
          <div class="dir-item-head">
            <span class="file-icon">📁</span>
            <span class="dir-item-title">${escapeHtml(dir.name)}</span>
          </div>
          <div class="dir-item-sub">${dir.count} 个下级文件</div>
        </button>
      </div>
    `).join("");
    html += `</div>`;
  }

  if (fileList.length > 0) {
    html += `
      <section class="group" style="margin-top:${dirList.length > 0 ? "16px" : "0"};">
        <div class="group-header">
          <h2 class="group-title">📄 当前目录文件</h2>
          <div class="group-count">${fileList.length} 个文件</div>
        </div>
        <ul class="file-list">
          ${fileList.map((file) => `
            <li class="file-item">
              <div class="file-icon">${getIcon(file.type)}</div>
              <div class="file-main">
                <a class="file-link" href="${toPagesUrl(file.viewPath)}" target="_blank" rel="noopener noreferrer">
                  ${escapeHtml(file.name)}
                </a>
                <div class="file-path">${escapeHtml(file.browsePath)}</div>
              </div>
              <div class="file-meta">
                <div class="meta-line">${formatBytes(file.size)}</div>
                <div class="meta-line">${formatDate(file.lastModified)}</div>
              </div>
            </li>
          `).join("")}
        </ul>
      </section>
    `;
  }

  directoryAreaEl.innerHTML = html;

  directoryAreaEl.querySelectorAll("[data-open-dir]").forEach((el) => {
    el.addEventListener("click", () => {
      const path = el.getAttribute("data-open-dir") || "";
      saveDirPath(path);
      renderDirectoryModule(allFiles);
    });
  });
}

function renderManifest(manifest, release, cacheLabel) {
  const directories = new Set();
  for (const file of manifest.files) {
    const parts = file.browsePath.split("/");
    parts.pop();
    while (parts.length) {
      directories.add(parts.join("/"));
      parts.pop();
    }
  }
  let path = currentDirPath;
  while (path && !directories.has(path)) {
    path = path.split("/").slice(0, -1).join("/");
  }
  if (path !== currentDirPath) saveDirPath(path);

  allFiles = manifest.files;
  repoInfoEl.textContent = `${manifest.owner || owner} / ${manifest.repo || repo}`;
  branchInfoEl.textContent = manifest.branch || fallbackBranch;
  cacheInfoEl.textContent = cacheLabel;
  updateInfoEl.textContent = formatDate(release.generatedAt);
  versionInfoEl.textContent = release.sourceCommit.slice(0, 7);
  syncStatusEl.textContent = cacheLabel;
  renderDirectoryModule(allFiles);
  renderTypeGroups(allFiles);
}

const releases = createReleaseSync({
  onManifest: renderManifest,
  onStatus(message, hasManifest) {
    syncStatusEl.textContent = message;
    if (!hasManifest) {
      directoryAreaEl.innerHTML = `<div class="error">${escapeHtml(message)}</div>`;
      contentAreaEl.innerHTML = "";
    }
  }
});

async function enableNotifications() {
  try {
    const { subscribeToRelease } = await import("./firebase-release.js");
    const unsubscribe = subscribeToRelease(releases.receiveRelease, (state) => {
      pushStatusEl.textContent = state === "connected" ? "Firebase 已连接" : "等待 Firebase，定期校验";
    });
    if (unsubscribe) return;
  } catch {
    // The same-origin version file remains available independently of Firebase.
  }
  pushStatusEl.textContent = "Pages 定期校验";
}

searchInputEl.addEventListener("input", () => {
  renderDirectoryModule(allFiles);
  renderTypeGroups(allFiles);
});

typeFilterEl.addEventListener("change", () => {
  renderDirectoryModule(allFiles);
  renderTypeGroups(allFiles);
});

sortSelectEl.addEventListener("change", () => {
  renderDirectoryModule(allFiles);
  renderTypeGroups(allFiles);
});

refreshBtnEl.addEventListener("click", () => releases.check({ force: true }));

goRootBtnEl.addEventListener("click", () => {
  saveDirPath("");
  renderDirectoryModule(allFiles);
});

goParentBtnEl.addEventListener("click", () => {
  if (!currentDirPath) return;
  const parts = currentDirPath.split("/");
  parts.pop();
  saveDirPath(parts.join("/"));
  renderDirectoryModule(allFiles);
});

function checkWhileVisible() {
  if (document.visibilityState === "visible") releases.check();
}

document.addEventListener("visibilitychange", checkWhileVisible);
window.addEventListener("focus", checkWhileVisible);
window.addEventListener("online", checkWhileVisible);
setInterval(checkWhileVisible, VERSION_CHECK_INTERVAL);

initTheme();
bindThemeEvents();
currentDirPath = loadDirPath();
releases.start();
enableNotifications();
