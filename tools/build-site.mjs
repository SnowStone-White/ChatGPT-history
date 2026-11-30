import { execFileSync } from "node:child_process";
import { createHash } from "node:crypto";
import fs from "node:fs";
import { createRequire } from "node:module";
import path from "node:path";
import { transformSync } from "esbuild";
import { renderHtmlNote } from "./render-html-note.mjs";
import { renderNote } from "./render-note.mjs";

const repoRoot = fs.realpathSync(process.cwd());
const outDir = path.join(repoRoot, "dist");
const require = createRequire(import.meta.url);
const legacyNotes = "FGTCTLC论文笔记";
const markdownPattern = /\.(?:md|markdown)$/i;
const htmlPattern = /\.html?$/i;
const rootProjectFiles = new Set(["index.html", "archive.html", "readme.md"]);
const frontendFiles = [
  "index.html", "home.css", "home.js", "archive.html", "script.js", "style.css", "theme.js",
  "release-sync.js", "article.css", "reader.js", "html-view.css", "html-view.js", "effects.js", "effects.css",
  "docs/index.html", "docs/design.html", "docs/architecture.html", "docs/publishing.html", "docs/docs.css",
];
const adminFiles = ["admin.css", "admin.js", "admin-preview.js"];
const outputHashes = new Map();

const extensions = {
  html: ["html", "htm"],
  pdf: ["pdf"],
  image: ["png", "jpg", "jpeg", "gif", "webp", "svg", "bmp", "ico", "avif"],
  text: ["md", "markdown", "txt", "json", "csv", "xml", "yml", "yaml"],
  code: ["js", "mjs", "cjs", "ts", "jsx", "tsx", "py", "java", "c", "cpp", "h", "hpp", "cs", "go", "rs", "php", "rb", "sh", "bat", "ps1", "css", "scss", "sql"],
  archive: ["zip", "rar", "7z", "tar", "gz"],
};

function git(args) {
  return execFileSync("git", args, { cwd: repoRoot, encoding: "utf8", maxBuffer: 32 * 1024 * 1024 });
}

function comparePaths(a, b) {
  return a === b ? 0 : a < b ? -1 : 1;
}

function hash(value) {
  return createHash("sha256").update(value).digest("hex");
}

function typeOf(relPath) {
  const extension = path.posix.extname(relPath).slice(1).toLowerCase();
  return Object.keys(extensions).find(type => extensions[type].includes(extension)) || "other";
}

function collectFiles() {
  // NUL delimiters preserve Unicode, whitespace and even newlines in Git paths.
  const files = git(["ls-files", "--cached", "--others", "--exclude-standard", "-z"]);
  return [...new Set(files.split("\0").filter(Boolean))].sort(comparePaths).flatMap(relPath => {
    const parts = relPath.split("/");
    if (parts.some(part => !part || part.startsWith("."))) return [];

    const source = path.join(repoRoot, relPath);
    const info = fs.lstatSync(source, { throwIfNoEntry: false });
    if (!info?.isFile()) return [];

    if (parts.length === 1) {
      if (rootProjectFiles.has(relPath.toLowerCase())) return [];
      if (markdownPattern.test(relPath) || htmlPattern.test(relPath)) {
        return [{ relPath, source, browsePath: `未分类/${relPath}` }];
      }
      const type = typeOf(relPath);
      return ["image", "pdf", "archive"].includes(type) ? [{ relPath, source }] : [];
    }
    if (parts[0] === "notes") {
      const name = parts.slice(1).join("/");
      return [{ relPath, source, browsePath: parts.length === 2 ? `未分类/${name}` : name }];
    }
    if (parts[0] === legacyNotes) return [{ relPath, source, browsePath: relPath }];
    if (parts[0] === "assets" && parts[1] !== "katex") return [{ relPath, source }];
    return [];
  });
}

function prepareOutput() {
  const current = fs.lstatSync(outDir, { throwIfNoEntry: false });
  if (path.dirname(outDir) !== repoRoot || (current && !current.isDirectory())) {
    throw new Error(`Cannot use ${outDir} as the site output directory`);
  }
  if (current) fs.rmSync(outDir, { recursive: true });
  fs.mkdirSync(outDir);
}

function writeAsset(relPath, body) {
  if (outputHashes.has(relPath)) throw new Error(`Duplicate output file: ${relPath}`);
  const destination = path.join(outDir, relPath);
  fs.mkdirSync(path.dirname(destination), { recursive: true });
  fs.writeFileSync(destination, body);
  const digest = hash(body);
  outputHashes.set(relPath, digest);
  return digest;
}

function copyAsset(relPath, source) {
  return writeAsset(relPath, fs.readFileSync(source));
}

function copyFrontend() {
  for (const relPath of frontendFiles) copyAsset(relPath, path.join(repoRoot, relPath));

  const adminOrigin = process.env.NOTES_ADMIN_URL?.trim();
  let adminUrl = "";
  if (adminOrigin) {
    const url = new URL(adminOrigin);
    if (url.protocol !== "https:" || url.username || url.password
        || url.pathname !== "/" || url.search || url.hash) {
      throw new Error("NOTES_ADMIN_URL must be the HTTPS root of the notebook admin service.");
    }
    adminUrl = url.href;
  }
  writeAsset("site-config.js", `export const adminUrl = ${JSON.stringify(adminUrl)};\n`);

  const adminSource = path.join(repoRoot, "admin", "public");
  const adminPage = fs.readFileSync(path.join(adminSource, "index.html"), "utf8");
  writeAsset("manage/index.html", adminPage.replace('<html lang="zh-CN">', '<html lang="zh-CN" data-static-admin>'));
  for (const relPath of adminFiles) copyAsset(`manage/${relPath}`, path.join(adminSource, relPath));

  const firebaseBundle = path.join(repoRoot, ".build", "firebase-release.js");
  if (fs.existsSync(firebaseBundle)) copyAsset("firebase-release.js", firebaseBundle);

  const katexDist = path.dirname(require.resolve("katex"));
  copyAsset("assets/katex/katex.min.css", path.join(katexDist, "katex.min.css"));
  const katexModule = fs.readFileSync(path.join(katexDist, "katex.mjs"), "utf8");
  writeAsset("assets/katex/katex.mjs", transformSync(katexModule, { format: "esm", minify: true, legalComments: "inline" }).code);
  const fonts = path.join(katexDist, "fonts");
  for (const font of fs.readdirSync(fonts)) {
    copyAsset(`assets/katex/fonts/${font}`, path.join(fonts, font));
  }
  const license = path.join(katexDist, "..", "LICENSE");
  if (fs.existsSync(license)) copyAsset("assets/katex/LICENSE", license);
}

function writeJson(relPath, value) {
  writeAsset(relPath, `${JSON.stringify(value, null, 2)}\n`);
}

async function build() {
  const sourceCommit = git(["rev-parse", "HEAD"]).trim();
  const releaseOrder = Number(process.env.GITHUB_RUN_NUMBER || 0) * 1_000_000 + Number(process.env.GITHUB_RUN_ATTEMPT || 0);
  const generatedAt = releaseOrder
    ? new Date().toISOString()
    : new Date(git(["show", "-s", "--format=%cI", sourceCommit]).trim()).toISOString();
  const branch = process.env.GITHUB_REF_NAME || git(["branch", "--show-current"]).trim() || "main";
  const [owner, repo] = (process.env.GITHUB_REPOSITORY || "SnowStone-White/ChatGPT-history").split("/");
  const sources = collectFiles();
  const notePages = new Map(sources
    .filter(({ relPath, browsePath }) => browsePath && (markdownPattern.test(relPath) || htmlPattern.test(relPath)))
    .map(({ relPath }) => [relPath, markdownPattern.test(relPath) ? `read/${relPath}.html` : `view/${relPath}`]));
  prepareOutput();
  copyFrontend();

  const files = [];
  for (const { relPath, source, browsePath } of sources) {
    const body = fs.readFileSync(source);
    const sha = writeAsset(relPath, body);
    if (!browsePath) continue;

    const viewPath = notePages.get(relPath) || relPath;
    const lastModified = git(["--literal-pathspecs", "log", "-1", "--format=%cI", "--", relPath]).trim() || null;
    if (markdownPattern.test(relPath)) {
      const markdown = body.toString("utf8");
      const category = path.posix.dirname(browsePath);
      const page = await renderNote({ sourcePath: relPath, viewPath, markdown, notePages, lastModified, category });
      writeAsset(viewPath, page);
    } else if (htmlPattern.test(relPath)) {
      writeAsset(viewPath, renderHtmlNote({ sourcePath: relPath, viewPath, originalHtml: body.toString("utf8") }));
    }

    files.push({
      path: relPath,
      name: path.posix.basename(relPath),
      type: typeOf(relPath),
      size: body.byteLength,
      lastModified,
      sha,
      viewPath,
      browsePath,
    });
  }

  const metadata = { schemaVersion: 1, owner, repo, branch, generatedAt, latestCommit: sourceCommit, releaseOrder, files };
  const outputs = [...outputHashes].sort(([a], [b]) => comparePaths(a, b));
  const buildId = hash(JSON.stringify({ metadata, outputs }));
  const manifestPath = `manifest.${buildId}.json`;
  const manifest = { ...metadata, buildId };
  const version = { schemaVersion: 1, buildId, manifestPath, sourceCommit, generatedAt, releaseOrder, filesCount: files.length };

  writeJson(manifestPath, manifest);
  writeJson("manifest.json", manifest);
  writeJson("version.json", version);
  console.log(`Built ${files.length} indexed files and ${notePages.size} reading pages.`);
}

await build();
