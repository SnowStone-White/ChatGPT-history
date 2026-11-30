import { createReleaseSync, VERSION_CHECK_INTERVAL } from "./release-sync.js";
import { adminUrl } from "./site-config.js";

const themeKey = "repo-index-theme-mode";
const directoryKey = "repo-index-dir-path::SnowStone-White/ChatGPT-history";
const byId = (id) => document.getElementById(id);
const collectionLinks = byId("collectionLinks");
const searchInput = byId("searchInput");
const sortSelect = byId("sortSelect");
const typeFilter = byId("typeFilter");
const themeSelect = byId("themeSelect");
const breadcrumbBar = byId("breadcrumbBar");
const directoryArea = byId("directoryArea");
const contentArea = byId("contentArea");
const viewButtons = document.querySelectorAll("[data-view]");

const types = {
  html: ["HTML", "<>"],
  pdf: ["PDF", "PDF"],
  image: ["图片", "IMG"],
  text: ["文本", "TXT"],
  code: ["代码", "{}"],
  archive: ["压缩包", "ZIP"],
  other: ["其他", "···"],
};

let allFiles = [];
let currentDirectory = readSetting(directoryKey) || "";
let activeView = "directory";
let hasManifest = false;

function readSetting(key) {
  try { return localStorage.getItem(key); } catch { return null; }
}

function writeSetting(key, value) {
  try { localStorage.setItem(key, value); } catch {}
}

function escapeHtml(value) {
  return String(value).replace(/[&<>"']/g, (symbol) => ({
    "&": "&amp;", "<": "&lt;", ">": "&gt;", '"': "&quot;", "'": "&#39;",
  })[symbol]);
}

function siteUrl(path) {
  return new URL(path.split("/").map(encodeURIComponent).join("/"), new URL("./", import.meta.url)).href;
}

function formatDate(value, displayTime = false) {
  const date = new Date(value || "");
  if (Number.isNaN(date.getTime())) return "";
  return displayTime
    ? date.toLocaleString("zh-CN", { hour12: false })
    : date.toLocaleDateString("zh-CN", { year: "numeric", month: "2-digit", day: "2-digit" }).replaceAll("/", ".");
}

function extension(path) {
  return path.match(/\.([^./]+)$/)?.[1].toLowerCase() || "";
}

function noteKind(file) {
  if (["md", "markdown"].includes(extension(file.path))) return ["Markdown", "MD"];
  return types[file.type] || types.other;
}

function filesInView() {
  const filter = typeFilter.value;
  const query = searchInput.value.trim().toLocaleLowerCase("zh-CN");
  const prefix = currentDirectory ? `${currentDirectory}/` : "";
  const files = allFiles.filter((file) =>
    file.browsePath.startsWith(prefix)
    && (filter === "all" || filter === file.type)
    && (!query || [file.name, file.path, file.browsePath, extension(file.path), noteKind(file)[0]]
      .some((text) => text.toLocaleLowerCase("zh-CN").includes(query)))
  );
  return files.sort((left, right) => {
    const byName = () => left.browsePath.localeCompare(right.browsePath, "zh-CN", { numeric: true });
    if (sortSelect.value === "name-asc") return byName();
    const first = Date.parse(left.lastModified);
    const second = Date.parse(right.lastModified);
    if (!Number.isFinite(first) || !Number.isFinite(second)) {
      return Number(Number.isFinite(second)) - Number(Number.isFinite(first)) || byName();
    }
    return (sortSelect.value === "time-asc" ? first - second : second - first) || byName();
  });
}

function folderCounts(files, baseDirectory = "") {
  const prefix = baseDirectory ? `${baseDirectory}/` : "";
  const folders = new Map();
  for (const file of files) {
    if (!file.browsePath.startsWith(prefix)) continue;
    const local = file.browsePath.slice(prefix.length);
    const slash = local.indexOf("/");
    if (slash < 0) continue;
    const name = local.slice(0, slash);
    folders.set(name, (folders.get(name) || 0) + 1);
  }
  return [...folders].sort(([left], [right]) =>
    (left === "未分类") - (right === "未分类") || left.localeCompare(right, "zh-CN"));
}

function renderCollections() {
  const top = currentDirectory.split("/")[0];
  const collections = [["全部笔记", allFiles.length], ...folderCounts(allFiles)];
  collectionLinks.innerHTML = collections.map(([name, count], index) => {
    const root = index === 0;
    const path = root ? "" : name;
    return `<button class="collection-button" type="button" data-directory="${escapeHtml(path)}" ${path === top ? 'aria-current="true"' : ""}>
      <span class="collection-glyph" aria-hidden="true">${root ? "▤" : "▱"}</span>
      <span>${escapeHtml(name)}</span><span class="collection-count">${count}</span>
    </button>`;
  }).join("");
}

function renderBreadcrumb() {
  const parts = currentDirectory ? ["全部笔记", ...currentDirectory.split("/")] : ["全部笔记"];
  breadcrumbBar.innerHTML = parts.map((name, index) => {
    const label = escapeHtml(name);
    if (index === parts.length - 1) return `<span aria-current="page">${label}</span>`;
    const path = parts.slice(1, index + 1).join("/");
    return `<button class="crumb-button" type="button" data-directory="${escapeHtml(path)}">${label}</button>
      <span aria-hidden="true">/</span>`;
  }).join("");
}

function renderNotes(files) {
  const rows = files.map((file) => {
    const title = file.name.replace(/\.(?:md|markdown|html?)$/i, "");
    const directory = file.browsePath.split("/").slice(0, -1).join("/");
    const date = formatDate(file.lastModified);
    const [kind, icon] = noteKind(file);
    return `<li class="note-row">
      <a class="file-link note-link" href="${escapeHtml(siteUrl(file.viewPath))}" target="_blank" rel="noopener noreferrer">
        <span class="note-icon" data-kind="${escapeHtml(file.type)}" aria-hidden="true">${escapeHtml(icon)}</span>
        <span class="note-copy">
          <span class="note-title">${escapeHtml(title || file.name)}</span>
          <span class="note-meta">
            <span>${escapeHtml(kind)}</span>
            ${directory ? `<span aria-hidden="true">·</span><span>${escapeHtml(directory)}</span>` : ""}
            ${date ? `<span aria-hidden="true">·</span><time datetime="${escapeHtml(file.lastModified)}">${date}</time>` : ""}
          </span>
        </span>
        <span class="note-arrow" aria-hidden="true">↗</span>
      </a>
    </li>`;
  });
  return rows.length ? `<ul class="note-list">${rows.join("")}</ul>` : "";
}

function renderDirectory(files) {
  if (!currentDirectory) {
    directoryArea.innerHTML = renderNotes(files) || '<p class="empty">没有符合条件的笔记。</p>';
    return;
  }
  const prefix = `${currentDirectory}/`;
  const childFolders = folderCounts(files, currentDirectory);
  // A search shows matches in subfolders, with each match retaining its folder metadata.
  if (searchInput.value.trim()) {
    directoryArea.innerHTML = renderNotes(files) || '<p class="empty">没有符合条件的笔记。</p>';
    return;
  }
  const directFiles = files.filter((file) => !file.browsePath.slice(prefix.length).includes("/"));
  const folders = childFolders.map(([name, count]) =>
    `<button class="folder-button" type="button" data-directory="${escapeHtml(prefix + name)}">
      <span class="collection-glyph" aria-hidden="true">▱</span><strong>${escapeHtml(name)}</strong>
      <span class="collection-count">${count}</span>
    </button>`
  );
  directoryArea.innerHTML = (folders.length ? `<div class="folder-grid">${folders.join("")}</div>` : "")
    + renderNotes(directFiles) || '<p class="empty">这个目录里没有符合条件的笔记。</p>';
}

function renderTypes(files) {
  const grouped = new Map();
  for (const file of files) {
    const [label] = noteKind(file);
    if (!grouped.has(label)) grouped.set(label, []);
    grouped.get(label).push(file);
  }
  contentArea.innerHTML = Array.from(grouped, ([label, entries]) =>
    `<section class="type-group"><h3>${escapeHtml(label)} · ${entries.length}</h3>${renderNotes(entries)}</section>`
  ).join("") || '<p class="empty">没有符合条件的笔记。</p>';
}

function renderLibrary() {
  renderBreadcrumb();
  byId("directoryView").hidden = activeView !== "directory";
  byId("typeView").hidden = activeView !== "type";
  viewButtons.forEach((button) => button.setAttribute("aria-pressed", String(button.dataset.view === activeView)));
  if (!hasManifest) return;
  const files = filesInView();
  if (activeView === "type") renderTypes(files);
  else renderDirectory(files);
}

function changeDirectory(path) {
  currentDirectory = path;
  activeView = "directory";
  writeSetting(directoryKey, path);
  renderCollections();
  renderLibrary();
  const active = Array.from(document.querySelectorAll(".collection-button")).find(
    (button) => button.dataset.directory === currentDirectory.split("/")[0]
  );
  active?.focus({ preventScroll: true });
}

function directoryClicked(event) {
  const button = event.target.closest("button[data-directory]");
  if (button) changeDirectory(button.dataset.directory);
}

function renderManifest(manifest, release, cacheLabel) {
  allFiles = manifest.files;
  hasManifest = true;
  const original = currentDirectory;
  while (currentDirectory && !allFiles.some((file) => file.browsePath.startsWith(`${currentDirectory}/`))) {
    currentDirectory = currentDirectory.split("/").slice(0, -1).join("/");
  }
  if (currentDirectory !== original) writeSetting(directoryKey, currentDirectory);
  byId("archiveCount").textContent = String(allFiles.length);
  byId("syncStatus").textContent = cacheLabel;
  byId("updateInfo").textContent = formatDate(release.generatedAt, true) || "—";
  byId("updateInfo").dateTime = release.generatedAt;
  byId("versionInfo").textContent = `GitHub · ${release.sourceCommit.slice(0, 7)}`;
  renderCollections();
  renderLibrary();
}

const releases = createReleaseSync({
  onManifest: renderManifest,
  onStatus(message, hasCachedManifest) {
    byId("syncStatus").textContent = message;
    if (!hasCachedManifest) {
      const error = `<p class="empty" data-error>${escapeHtml(message)}</p>`;
      directoryArea.innerHTML = error;
      contentArea.innerHTML = error;
    }
  },
});

function showPushStatus(state) {
  byId("pushIndicator").dataset.state = state;
  byId("pushStatus").textContent = state === "connected" ? "Firebase 已连接" : "Pages 定期校验";
}

async function enableNotifications() {
  try {
    const { subscribeToRelease } = await import("./firebase-release.js");
    if (subscribeToRelease(releases.receiveRelease, showPushStatus)) return;
  } catch {}
  showPushStatus("unavailable");
}

function checkWhileVisible() {
  if (document.visibilityState === "visible") releases.check();
}

const themeModes = ["dark", "light", "auto"];
const preferredMode = readSetting(themeKey);
const initialMode = themeModes.includes(preferredMode) ? preferredMode : "dark";
function applyTheme(mode) {
  const isDay = new Date().getHours() >= 7 && new Date().getHours() < 19;
  document.documentElement.dataset.theme = mode === "auto" ? (isDay ? "light" : "dark") : mode;
}

themeSelect.value = initialMode;
if (!preferredMode) writeSetting(themeKey, initialMode);
applyTheme(initialMode);
themeSelect.addEventListener("change", () => {
  writeSetting(themeKey, themeSelect.value);
  applyTheme(themeSelect.value);
});

if (adminUrl) {
  byId("manageLink").href = adminUrl;
  byId("manageLabel").textContent = "管理笔记";
}
[collectionLinks, breadcrumbBar, directoryArea].forEach((element) => element.addEventListener("click", directoryClicked));
viewButtons.forEach((button) => button.addEventListener("click", () => {
  activeView = button.dataset.view;
  renderLibrary();
}));
searchInput.addEventListener("input", renderLibrary);
typeFilter.addEventListener("change", renderLibrary);
sortSelect.addEventListener("change", renderLibrary);
byId("refreshBtn").addEventListener("click", () => releases.check({ force: true }));
document.addEventListener("visibilitychange", checkWhileVisible);
window.addEventListener("focus", checkWhileVisible);
window.addEventListener("online", checkWhileVisible);
setInterval(checkWhileVisible, VERSION_CHECK_INTERVAL);

renderCollections();
releases.start();
enableNotifications();
