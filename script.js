import { createReleaseSync, VERSION_CHECK_INTERVAL } from "./release-sync.js";
import { adminUrl } from "./site-config.js";
import { initializeTheme } from "./theme.js";

const directoryKey = "repo-index-dir-path::SnowStone-White/ChatGPT-history";
const byId = (id) => document.getElementById(id);
const collectionLinks = byId("collectionLinks");
const searchInput = byId("searchInput");
const clearSearchButton = byId("clearSearch");
const resultCount = byId("resultCount");
const sortSelect = byId("sortSelect");
const typeFilter = byId("typeFilter");
const breadcrumbBar = byId("breadcrumbBar");
const directoryArea = byId("directoryArea");
const contentArea = byId("contentArea");
const directoryView = byId("directoryView");
const typeView = byId("typeView");
const viewButtons = document.querySelectorAll("[data-view]");
const reducedMotion = window.matchMedia("(prefers-reduced-motion: reduce)");
const archiveParams = new URLSearchParams(location.search);
const compareNoteNames = new Intl.Collator("zh-CN", { numeric: true }).compare;
const compareFolderNames = new Intl.Collator("zh-CN").compare;
const filesByOrder = new Map();
const noteRows = new WeakMap();
const resultMarkup = new WeakMap();

searchInput.value = archiveParams.get("q") ?? "";
clearSearchButton.hidden = !searchInput.value;
const requestedType = archiveParams.get("type");
if ([...typeFilter.options].some((option) => option.value === requestedType)) typeFilter.value = requestedType;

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
let currentDirectory = archiveParams.get("dir") ?? readSetting(directoryKey) ?? "";
let activeView = "directory";
let hasManifest = false;
let panelAnimation;
let searchFrame = 0;
let renderedDirectory;
let renderedView;
let selectedCollection;

function readSetting(key) {
  try { return localStorage.getItem(key); } catch { return null; }
}

function rememberDirectory() {
  try { localStorage.setItem(directoryKey, currentDirectory); } catch {}
  updateArchiveUrl({ includeDirectory: true });
}

function updateArchiveUrl({ includeDirectory = false } = {}) {
  const url = new URL(location.href);
  if (includeDirectory) url.searchParams.set("dir", currentDirectory);
  const query = searchInput.value.trim();
  if (query) url.searchParams.set("q", query);
  else url.searchParams.delete("q");
  if (typeFilter.value === "all") url.searchParams.delete("type");
  else url.searchParams.set("type", typeFilter.value);
  if (url.href !== location.href) history.replaceState(history.state, "", url);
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

function indexNote(file) {
  const extension = file.path.match(/\.([^./]+)$/)?.[1].toLowerCase() || "";
  const markdown = extension === "md" || extension === "markdown";
  const [kind, icon] = markdown ? ["Markdown", "MD"] : types[file.type] || types.other;
  const searchFields = [file.name, file.path, file.browsePath, extension, kind].map((text) => text.toLocaleLowerCase("zh-CN"));
  return { ...file, markdown, kind, icon, searchFields, modified: Date.parse(file.lastModified) };
}

function sortedNotes(order) {
  const previous = filesByOrder.get(order);
  if (previous) return previous;
  const sorted = [...allFiles].sort((left, right) => {
    if (order !== "name-asc") {
      const first = Number.isFinite(left.modified);
      const second = Number.isFinite(right.modified);
      if (first !== second) return Number(second) - Number(first);
      if (first && left.modified !== right.modified) {
        return order === "time-asc" ? left.modified - right.modified : right.modified - left.modified;
      }
    }
    return compareNoteNames(left.browsePath, right.browsePath);
  });
  filesByOrder.set(order, sorted);
  return sorted;
}

function filesInView() {
  const filter = typeFilter.value;
  const query = searchInput.value.trim().toLocaleLowerCase("zh-CN");
  const prefix = currentDirectory ? `${currentDirectory}/` : "";
  return sortedNotes(sortSelect.value).filter((file) =>
    file.browsePath.startsWith(prefix)
    && (filter === "all" || (filter === "markdown" ? file.markdown : filter === file.type))
    && (!query || file.searchFields.some((text) => text.includes(query))));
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
    (left === "未分类") - (right === "未分类") || compareFolderNames(left, right));
}

function updateSelectedCollection() {
  const top = currentDirectory.split("/")[0];
  const next = Array.from(collectionLinks.children).find(button => button.dataset.directory === top);
  if (next !== selectedCollection) {
    selectedCollection?.removeAttribute("aria-current");
    next?.setAttribute("aria-current", "true");
    selectedCollection = next;
  }
  return next;
}

function renderCollections() {
  const collections = [["全部笔记", allFiles.length], ...folderCounts(allFiles)];
  collectionLinks.innerHTML = collections.map(([name, count], index) => {
    const root = index === 0;
    const path = root ? "" : name;
    return `<button class="collection-button" type="button" data-directory="${escapeHtml(path)}">
      <span class="collection-glyph" aria-hidden="true">${root ? "▤" : "▱"}</span>
      <span>${escapeHtml(name)}</span><span class="collection-count">${count}</span>
    </button>`;
  }).join("");
  updateSelectedCollection();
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

function noteRow(file) {
  const previous = noteRows.get(file);
  if (previous !== undefined) return previous;
  const title = file.name.replace(/\.(?:md|markdown|html?)$/i, "");
  const directory = file.browsePath.split("/").slice(0, -1).join("/");
  const date = formatDate(file.lastModified);
  const { kind, icon } = file;
  const separateTab = file.viewPath === file.path && file.type !== "html";
  const row = `<li class="note-row">
      <a class="file-link note-link" href="${escapeHtml(siteUrl(file.viewPath))}"${separateTab ? ' target="_blank" rel="noopener noreferrer"' : ""}>
        <span class="note-icon" data-kind="${escapeHtml(file.type)}" aria-hidden="true">${escapeHtml(icon)}</span>
        <span class="note-copy">
          <span class="note-title">${escapeHtml(title || file.name)}</span>
          <span class="note-meta">
            <span>${escapeHtml(kind)}</span>
            ${directory ? `<span aria-hidden="true">·</span><span>${escapeHtml(directory)}</span>` : ""}
            ${date ? `<span aria-hidden="true">·</span><time datetime="${escapeHtml(file.lastModified)}">${date}</time>` : ""}
          </span>
        </span>
        <span class="note-arrow" aria-hidden="true">${separateTab ? "↗" : "→"}</span>
      </a>
    </li>`;
  noteRows.set(file, row);
  return row;
}

function renderNotes(files) {
  return files.length ? `<ul class="note-list">${files.map(noteRow).join("")}</ul>` : "";
}

function showResults(container, markup) {
  if (resultMarkup.get(container) === markup) return;
  container.innerHTML = markup;
  resultMarkup.set(container, markup);
}

function renderDirectory(files) {
  // A search shows matches in subfolders, with each match retaining its folder metadata.
  if (!currentDirectory || searchInput.value.trim()) {
    showResults(directoryArea, renderNotes(files) || '<p class="empty">没有符合条件的笔记。</p>');
    return;
  }
  const prefix = `${currentDirectory}/`;
  const childFolders = folderCounts(files, currentDirectory);
  const directFiles = files.filter((file) => !file.browsePath.slice(prefix.length).includes("/"));
  const folders = childFolders.map(([name, count]) =>
    `<button class="folder-button" type="button" data-directory="${escapeHtml(prefix + name)}">
      <span class="collection-glyph" aria-hidden="true">▱</span><strong>${escapeHtml(name)}</strong>
      <span class="collection-count">${count}</span>
    </button>`
  );
  const markup = (folders.length ? `<div class="folder-grid">${folders.join("")}</div>` : "") + renderNotes(directFiles);
  showResults(directoryArea, markup || '<p class="empty">这个目录里没有符合条件的笔记。</p>');
}

function renderTypes(files) {
  const grouped = new Map();
  for (const file of files) {
    const label = file.kind;
    if (!grouped.has(label)) grouped.set(label, []);
    grouped.get(label).push(file);
  }
  const markup = Array.from(grouped, ([label, entries]) =>
    `<section class="type-group"><h3>${escapeHtml(label)} · ${entries.length}</h3>${renderNotes(entries)}</section>`
  ).join("");
  showResults(contentArea, markup || '<p class="empty">没有符合条件的笔记。</p>');
}

function renderLibrary() {
  if (renderedDirectory !== currentDirectory) {
    renderBreadcrumb();
    renderedDirectory = currentDirectory;
  }
  if (renderedView !== activeView) {
    directoryView.hidden = activeView !== "directory";
    typeView.hidden = activeView !== "type";
    viewButtons.forEach((button) => button.setAttribute("aria-pressed", String(button.dataset.view === activeView)));
    renderedView = activeView;
  }
  if (!hasManifest) return;
  const files = filesInView();
  const filtered = Boolean(searchInput.value.trim()) || typeFilter.value !== "all";
  resultCount.hidden = !filtered && !currentDirectory;
  const count = filtered ? `匹配 ${files.length} 份` : `${files.length} 份`;
  if (resultCount.textContent !== count) resultCount.textContent = count;
  if (activeView === "type") renderTypes(files);
  else renderDirectory(files);
}

function scheduleSearch() {
  if (searchFrame) return;
  searchFrame = requestAnimationFrame(() => {
    searchFrame = 0;
    clearSearchButton.hidden = !searchInput.value;
    updateArchiveUrl();
    renderLibrary();
  });
}

function clearSearch() {
  searchInput.value = "";
  searchInput.focus({ preventScroll: true });
  scheduleSearch();
}

function switchLibrary() {
  panelAnimation?.cancel();
  renderLibrary();
  if (!hasManifest || reducedMotion.matches || document.documentElement.dataset.effects !== "on") return;
  const panel = activeView === "type" ? typeView : directoryView;
  panelAnimation = panel.animate?.([
    { opacity: .6, transform: "translateY(7px)" },
    { opacity: 1, transform: "translateY(0)" },
  ], { duration: 250, easing: "cubic-bezier(.2, .7, .3, 1)" });
}

function changeDirectory(path) {
  if (currentDirectory === path && activeView === "directory") return;
  currentDirectory = path;
  activeView = "directory";
  rememberDirectory();
  const active = updateSelectedCollection();
  switchLibrary();
  active?.focus({ preventScroll: true });
}

function directoryClicked(event) {
  const button = event.target.closest("button[data-directory]");
  if (button) changeDirectory(button.dataset.directory);
}

function renderManifest(manifest, release, cacheLabel) {
  allFiles = manifest.files.map(indexNote);
  filesByOrder.clear();
  hasManifest = true;
  // An older cached index may not contain the category named in a shared URL yet.
  if (cacheLabel !== "本地缓存" || !archiveParams.has("dir")) {
    const original = currentDirectory;
    while (currentDirectory && !allFiles.some((file) => file.browsePath.startsWith(`${currentDirectory}/`))) {
      currentDirectory = currentDirectory.split("/").slice(0, -1).join("/");
    }
    if (currentDirectory !== original) rememberDirectory();
  }
  byId("archiveCount").textContent = String(allFiles.length);
  byId("syncStatus").textContent = cacheLabel;
  byId("updateInfo").textContent = formatDate(release.generatedAt, true) || "—";
  byId("updateInfo").dateTime = release.generatedAt;
  renderCollections();
  renderLibrary();
}

const releases = createReleaseSync({
  onManifest: renderManifest,
  onStatus(message, hasCachedManifest) {
    byId("syncStatus").textContent = message;
    if (!hasCachedManifest) {
      const error = `<p class="empty" data-error>${escapeHtml(message)}</p>`;
      showResults(directoryArea, error);
      showResults(contentArea, error);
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

initializeTheme();

if (adminUrl) {
  const manageLink = byId("manageLink");
  manageLink.href = adminUrl;
  manageLink.hidden = false;
}
[collectionLinks, breadcrumbBar, directoryArea].forEach((element) => element.addEventListener("click", directoryClicked));
viewButtons.forEach((button) => button.addEventListener("click", () => {
  if (activeView === button.dataset.view) return;
  activeView = button.dataset.view;
  switchLibrary();
}));
searchInput.addEventListener("input", (event) => {
  if (!event.isComposing) scheduleSearch();
});
searchInput.addEventListener("compositionend", scheduleSearch);
searchInput.addEventListener("keydown", (event) => {
  if (event.key !== "Escape" || event.isComposing || !searchInput.value) return;
  event.preventDefault();
  clearSearch();
});
clearSearchButton.addEventListener("click", clearSearch);
typeFilter.addEventListener("change", () => {
  updateArchiveUrl();
  switchLibrary();
});
sortSelect.addEventListener("change", switchLibrary);
reducedMotion.addEventListener("change", () => panelAnimation?.cancel());
byId("refreshBtn").addEventListener("click", () => releases.check({ force: true }));
document.addEventListener("visibilitychange", checkWhileVisible);
window.addEventListener("focus", checkWhileVisible);
window.addEventListener("online", checkWhileVisible);
setInterval(checkWhileVisible, VERSION_CHECK_INTERVAL);

renderCollections();
releases.start();
enableNotifications();
