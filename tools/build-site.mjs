import { execFileSync } from "node:child_process";
import { createHash } from "node:crypto";
import fs from "node:fs";
import { createRequire } from "node:module";
import path from "node:path";
import { transformSync } from "esbuild";
import { renderHtmlNote } from "./render-html-note.mjs";
import { renderNote } from "./render-note.mjs";

const repoRoot = fs.realpathSync(process.cwd());
const cloudflarePrivate = process.env.NOTES_CLOUDFLARE_BUILD === "1";
const cloudflareApiOnly = process.env.NOTES_CLOUDFLARE_BUILD === "api";
const outDir = path.join(repoRoot, cloudflarePrivate || cloudflareApiOnly ? "dist-cloudflare" : "dist");
const require = createRequire(import.meta.url);
const legacyNotes = "FGTCTLC论文笔记";
const markdownPattern = /\.(?:md|markdown)$/i;
const htmlPattern = /\.html?$/i;
const rootProjectFiles = new Set(["index.html", "archive.html", "private.html", "readme.md"]);
const guideRedirects = new Map([
  ["docs/index.html", "notes/网站说明/网站概览.html"],
  ["docs/design.html", "notes/网站说明/界面与交互设计.html"],
  ["docs/architecture.html", "notes/网站说明/技术架构与性能.html"],
  ["docs/publishing.html", "notes/网站说明/笔记维护与发布.html"],
]);
const standaloneGuides = new Set(guideRedirects.values());
const frontendFiles = [
  "index.html", "home.css", "home.js", "archive.html", "script.js", "style.css", "theme.js",
  "release-sync.js", "article.css", "reader.js", "html-view.css", "html-view.js", "effects.js", "effects.css",
  "private.html", "private.css", "private.js", "private-entry.js", "cloudflare-private.js",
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
    if (parts.some(part => /^(?:private|private-notes|保密|保密笔记|私密笔记)$/i.test(part))) {
      throw new Error("A private notes directory was found in the public checkout.");
    }
    if (/\.(?:xhtml|xht|svg|svgz|xml)$/i.test(relPath)) return [];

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
    if (parts[0] === "assets" && /\.(?:png|jpe?g|gif|webp|avif|css)$/i.test(relPath)) return [{ relPath, source }];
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
  const apiSetting = process.env.NOTES_CLOUDFLARE_API_URL?.trim();
  let privateApiOrigin = "";
  if (apiSetting && !cloudflarePrivate) {
    const url = new URL(apiSetting);
    if (url.protocol !== "https:" || url.username || url.password || url.port
        || url.pathname !== "/" || url.search || url.hash || !url.hostname.endsWith(".pages.dev")) {
      throw new Error("NOTES_CLOUDFLARE_API_URL must be the HTTPS root of the Cloudflare Pages API.");
    }
    privateApiOrigin = url.origin;
  }
  for (const relPath of frontendFiles) {
    const source = path.join(repoRoot, relPath);
    if (relPath === "private.html" && privateApiOrigin) {
      const loginPage = fs.readFileSync(source, "utf8");
      writeAsset(relPath, loginPage.replace(/connect-src ([^;]+);/u, `connect-src $1 ${privateApiOrigin};`));
    } else {
      copyAsset(relPath, source);
    }
  }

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
  writeAsset("site-config.js", `export const adminUrl = ${JSON.stringify(adminUrl)};\n`
    + `export const cloudflarePrivate = ${cloudflarePrivate};\n`
    + `export const privateApiOrigin = ${JSON.stringify(privateApiOrigin)};\n`
    + 'export const privatePrimaryUrl = "";\n');

  const adminSource = path.join(repoRoot, "admin", "public");
  const adminPage = fs.readFileSync(path.join(adminSource, "index.html"), "utf8");
  writeAsset("manage/index.html", adminPage.replace('<html lang="zh-CN">', '<html lang="zh-CN" data-static-admin>'));
  for (const relPath of adminFiles) copyAsset(`manage/${relPath}`, path.join(adminSource, relPath));

  if (cloudflarePrivate) {
    copyAsset("_worker.js", path.join(repoRoot, "cloudflare", "private-api.mjs"));
    writeAsset("_routes.json", '{"version":1,"include":["/api/private/*"],"exclude":[]}\n');
    writeAsset("firebase-release.js", "export function subscribeToRelease() { return null; }\n");
  } else {
    for (const name of ["firebase-release.js", "firebase-private.js"]) {
      const firebaseBundle = path.join(repoRoot, ".build", name);
      if (fs.existsSync(firebaseBundle)) copyAsset(name, firebaseBundle);
    }
  }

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

function writeGuideRedirects(notePages) {
  for (const [legacyPath, guidePath] of guideRedirects) {
    if (!notePages.has(guidePath)) continue;
    const target = path.posix.relative(path.posix.dirname(legacyPath), guidePath)
      .split("/").map(encodeURIComponent).join("/");
    writeAsset(legacyPath, `<!doctype html>
<html lang="zh-CN">
<head>
  <meta charset="utf-8">
  <meta name="viewport" content="width=device-width, initial-scale=1">
  <link rel="canonical" href="${target}">
  <title>网站说明 · 夜读笔记</title>
  <script>location.replace(${JSON.stringify(target)} + location.search + location.hash);</script>
</head>
<body><p>网站说明已移入笔记档案。<a href="${target}">打开说明笔记</a></p></body>
</html>
`);
  }
}

function writeJson(relPath, value) {
  writeAsset(relPath, `${JSON.stringify(value, null, 2)}\n`);
}

async function build() {
  if (cloudflareApiOnly) {
    prepareOutput();
    copyAsset("_worker.js", path.join(repoRoot, "cloudflare", "private-api.mjs"));
    writeAsset("_routes.json", '{"version":1,"include":["/*"],"exclude":[]}\n');
    writeAsset("index.html", '<!doctype html><html lang="zh-CN"><meta charset="utf-8">'
      + '<title>夜读笔记</title><a href="https://snowstone-white.github.io/ChatGPT-history/">打开夜读笔记</a></html>');
    console.log("Built the Cloudflare private API.");
    return;
  }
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
    .map(({ relPath }) => {
      if (standaloneGuides.has(relPath)) return [relPath, relPath];
      return [relPath, markdownPattern.test(relPath) ? `read/${relPath}.html` : `view/${relPath}`];
    }));
  prepareOutput();
  copyFrontend();
  writeGuideRedirects(notePages);

  const files = [];
  for (const { relPath, source, browsePath } of sources) {
    const body = fs.readFileSync(source);
    const exportedHtml = browsePath && htmlPattern.test(relPath) && !standaloneGuides.has(relPath);
    const downloadPath = exportedHtml ? `source-download/${relPath}.txt` : relPath;
    const sha = writeAsset(downloadPath, body);
    if (!browsePath) continue;

    const viewPath = notePages.get(relPath) || relPath;
    const lastModified = git(["--literal-pathspecs", "log", "-1", "--format=%cI", "--", relPath]).trim() || null;
    if (markdownPattern.test(relPath)) {
      const markdown = body.toString("utf8");
      const category = path.posix.dirname(browsePath);
      const page = await renderNote({ sourcePath: relPath, viewPath, markdown, notePages, lastModified, category });
      writeAsset(viewPath, page);
    } else if (exportedHtml) {
      const originalHtml = body.toString("utf8");
      writeAsset(viewPath, renderHtmlNote({ sourcePath: relPath, viewPath, originalHtml, downloadPath }));
      writeAsset(relPath, renderHtmlNote({ sourcePath: relPath, viewPath: relPath, originalHtml, downloadPath }));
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
