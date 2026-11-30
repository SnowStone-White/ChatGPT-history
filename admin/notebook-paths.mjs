export const REPOSITORY = "SnowStone-White/ChatGPT-history";
export const BRANCH = "main";
export const OWNER_ID = 134767508;
export const SITE_URL = "https://snowstone-white.github.io/ChatGPT-history/";

export const FILE_LIMIT = 8 * 1024 * 1024;
export const UPLOAD_LIMIT = 24 * 1024 * 1024;
export const UPLOAD_COUNT_LIMIT = 20;
export const REQUEST_LIMIT = 25 * 1024 * 1024;

const NOTE_EXTENSIONS = new Set(["md", "markdown", "html", "htm"]);
const IMAGE_EXTENSIONS = new Set(["png", "jpeg", "jpg", "webp", "gif", "avif"]);
const ATTACHMENT_EXTENSIONS = new Set(["pdf", "txt", "csv", "json", "zip"]);
const ROOT_PROJECT_FILES = new Set(["index.html", "archive.html", "readme.md"]);
const LEGACY_CATEGORY = "FGTCTLC论文笔记";
const encoder = new TextEncoder();

function extension(path) {
  return path.split("/").at(-1)?.match(/\.([^.]+)$/u)?.[1]?.toLowerCase() ?? "";
}

export function isNotePath(path) {
  return NOTE_EXTENSIONS.has(extension(path));
}

export function isEditablePath(path) {
  return ["md", "markdown"].includes(extension(path));
}

export function fileType(path) {
  const ext = extension(path);
  if (isEditablePath(path)) return "markdown";
  if (NOTE_EXTENSIONS.has(ext)) return "html";
  if (IMAGE_EXTENSIONS.has(ext)) return "image";
  return "attachment";
}

export function isPath(path) {
  if (typeof path !== "string" || !path || path.length > 500) return false;
  return path.split("/").every(part => (
    part.length > 0 && part.length <= 200 && encoder.encode(part).length <= 250 && !part.startsWith(".")
    && part === part.trim() && !part.endsWith(".")
    && !/[<>:"\\|?*\u0000-\u001f\u007f]/u.test(part)
    && !/^(?:con|prn|aux|nul|com[1-9¹²³]|lpt[1-9¹²³])(?:\.|$)/iu.test(part)
  ));
}

export function isUploadPath(path) {
  return isPath(path) && (isNotePath(path)
    || IMAGE_EXTENSIONS.has(extension(path))
    || ATTACHMENT_EXTENSIONS.has(extension(path)));
}

export function isManagedPath(path) {
  if (!isPath(path)) return false;
  const parts = path.split("/");
  if (parts.length > 1) return parts[0] === "notes" || parts[0] === LEGACY_CATEGORY;
  return isNotePath(path) && !ROOT_PROJECT_FILES.has(path.toLowerCase());
}

export function categoriesIn(tree) {
  return tree
    .filter(entry => entry.type === "tree" && entry.path.startsWith("notes/") && isPath(entry.path))
    .map(entry => entry.path.slice("notes/".length))
    .sort((a, b) => a.localeCompare(b, "zh-CN"));
}

export function listFiles(tree) {
  return tree
    .filter(entry => entry.type === "blob" && entry.mode.startsWith("100") && isManagedPath(entry.path))
    .map(({ path, sha, size }) => ({
      path, sha, size: size ?? 0, type: fileType(path), editable: isEditablePath(path),
    }))
    .sort((a, b) => a.path.localeCompare(b.path, "zh-CN"));
}
