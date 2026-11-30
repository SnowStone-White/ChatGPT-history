import { createReleaseSync, VERSION_CHECK_INTERVAL } from "./release-sync.js";
import { adminUrl } from "./site-config.js";
import { initializeTheme } from "./theme.js";

const byId = (id) => document.getElementById(id);
const dateFormatter = new Intl.DateTimeFormat("zh-CN", {
  year: "numeric", month: "2-digit", day: "2-digit",
});
const noteTypes = {
  html: "HTML",
  htm: "HTML",
  md: "MD",
  markdown: "MD",
  pdf: "PDF",
  txt: "TXT",
};
const recentNotes = byId("recentNotes");
const collectionList = byId("homeCollections");
const collectionSummary = byId("collectionSummary");
const homeStatus = byId("homeStatus");

function element(tag, className = "", content = "") {
  const node = document.createElement(tag);
  if (className) node.className = className;
  node.textContent = content;
  return node;
}

function sortNames(left, right) {
  return left.localeCompare(right, "zh-CN", { numeric: true });
}

function timestamp(value) {
  return typeof value === "string" ? Date.parse(value) : NaN;
}

function noteItem(file) {
  const item = element("li");
  const link = element("a", "home-note");
  const path = file.viewPath.split("/").map(encodeURIComponent).join("/");
  link.href = new URL(path, import.meta.url);

  const extension = file.path.split(".").at(-1).toLowerCase();
  const type = Object.hasOwn(noteTypes, extension) ? noteTypes[extension] : "文件";
  const badge = element("span", "home-note-type", type);
  badge.setAttribute("aria-hidden", "true");
  const title = file.name.replace(/\.(?:md|markdown|html?)$/i, "") || file.name;
  const directory = file.browsePath.split("/").slice(0, -1).join(" / ");
  const content = element("span", "home-note-content");
  content.append(element("span", "home-note-title", title), element("span", "home-note-directory", directory));
  link.append(badge, content);

  const date = timestamp(file.lastModified);
  if (Number.isFinite(date)) {
    const updated = element("time", "home-note-date", dateFormatter.format(date));
    updated.dateTime = new Date(date).toISOString();
    link.append(updated);
  }
  item.append(link);
  return item;
}

function collectionItem(name, count) {
  const item = element("li");
  const link = element("a", "home-collection");
  const target = new URL("./archive.html", import.meta.url);
  target.searchParams.set("dir", name);
  link.href = target;

  const folder = element("span", "home-folder");
  const arrow = element("span", "home-collection-arrow", "→");
  folder.setAttribute("aria-hidden", "true");
  arrow.setAttribute("aria-hidden", "true");
  link.append(
    folder,
    element("span", "home-collection-name", name),
    element("span", "home-collection-count", `${count} 份`),
    arrow,
  );
  item.append(link);
  return item;
}

function renderHome(manifest, release) {
  const files = manifest.files;
  const categories = new Map();
  for (const file of files) {
    const [category] = file.browsePath.split("/");
    categories.set(category, (categories.get(category) || 0) + 1);
  }

  const recent = files
    .map((file) => ({ file, date: timestamp(file.lastModified) || 0 }))
    .sort((left, right) => right.date - left.date || sortNames(left.file.browsePath, right.file.browsePath))
    .slice(0, 4);
  const collections = [...categories]
    .sort(([leftName, leftCount], [rightName, rightCount]) =>
      rightCount - leftCount || sortNames(leftName, rightName))
    .slice(0, 5);

  const active = document.activeElement;
  const focusedLink = recentNotes.contains(active) || collectionList.contains(active) ? active.href : "";
  recentNotes.replaceChildren(...recent.map(({ file }) => noteItem(file)));
  collectionList.replaceChildren(...collections.map(([name, count]) => collectionItem(name, count)));
  if (focusedLink) {
    document.querySelector(`.home-shelves a[href="${CSS.escape(focusedLink)}"]`)?.focus({ preventScroll: true });
  }

  collectionSummary.textContent = `${categories.size} 类 · ${files.length} 份`;
  collectionSummary.hidden = !files.length;
  if (!files.length) homeStatus.textContent = "档案中暂时没有笔记。";
  homeStatus.hidden = files.length > 0;
  if (files.length) {
    recentNotes.classList.add("home-content-enter");
    collectionList.classList.add("home-content-enter");
  }
  byId("versionInfo").textContent = `GitHub · ${release.sourceCommit.slice(0, 7)}`;
}

const releases = createReleaseSync({
  onManifest: renderHome,
  onStatus(message, hasCachedManifest) {
    if (!hasCachedManifest) homeStatus.textContent = message;
  },
});

async function enableNotifications() {
  try {
    const { subscribeToRelease } = await import("./firebase-release.js");
    subscribeToRelease(releases.receiveRelease, () => {});
  } catch {
    // Pages still checks for version changes when Firebase is unavailable.
  }
}

function checkWhileVisible() {
  if (document.visibilityState === "visible") releases.check();
}

function redirectArchiveHash() {
  if (location.hash !== "#archive") return false;
  location.replace(new URL("./archive.html#archive", import.meta.url));
  return true;
}

if (!redirectArchiveHash()) {
  initializeTheme();
  if (adminUrl) {
    byId("manageLink").href = adminUrl;
    byId("manageLabel").textContent = "管理笔记";
  }
  document.addEventListener("visibilitychange", checkWhileVisible);
  window.addEventListener("focus", checkWhileVisible);
  window.addEventListener("online", checkWhileVisible);
  window.addEventListener("hashchange", redirectArchiveHash);
  setInterval(checkWhileVisible, VERSION_CHECK_INTERVAL);
  releases.start();
  enableNotifications();
}
