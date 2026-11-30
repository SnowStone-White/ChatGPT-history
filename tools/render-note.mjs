import { posix as path } from "node:path";
import GithubSlugger, { slug } from "github-slugger";
import rehypeKatex from "rehype-katex";
import rehypeStringify from "rehype-stringify";
import remarkGfm from "remark-gfm";
import remarkMath from "remark-math";
import remarkParse from "remark-parse";
import remarkRehype from "remark-rehype";
import { unified } from "unified";

const siteRoot = new URL("https://notes.invalid/");
const external = /^[a-z][a-z\d+.-]*:|^\/\//i;
const dateFormat = new Intl.DateTimeFormat("zh-CN", { dateStyle: "long", timeZone: "Asia/Shanghai" });

function encodePath(value) {
  return value.split("/").map(encodeURIComponent).join("/");
}

function relativeUrl(from, to) {
  return encodePath(path.relative(path.dirname(from), to) || ".");
}

function linkFromNote(value, sourcePath, viewPath, notePages, isImage) {
  const url = value.trim();
  if (!url || url.startsWith("#") || url.startsWith("?")) return url;

  if (external.test(url)) {
    if (isImage && /^data:image\/(?:png|jpe?g|gif|webp|avif);base64,[a-z\d+/]+={0,2}$/i.test(url)) return url;
    const allowed = isImage ? /^(?:https?:|\/\/)/i : /^(?:https?:|mailto:|tel:|\/\/)/i;
    return allowed.test(url) ? url : undefined;
  }

  // Resolve relative to the original source first, then link from the reading page.
  // Protect against a browser interpreting a backslash or malformed escape differently.
  if (url.includes("\\")) return undefined;

  try {
    const resolved = new URL(url, new URL(encodePath(sourcePath), siteRoot));
    const segments = resolved.pathname.slice(1)
      .split("/")
      .map(segment => decodeURIComponent(segment));
    if (segments.some(segment => segment === "." || segment === ".." || /[\/\\\x00-\x1f\x7f]/.test(segment))) {
      return undefined;
    }
    const destination = segments.join("/");
    const target = (isImage ? undefined : notePages.get(destination)) || destination || "index.html";
    const trailingSlash = destination.endsWith("/") ? "/" : "";
    return relativeUrl(viewPath, target) + trailingSlash + resolved.search + resolved.hash;
  } catch {
    return undefined;
  }
}

function textOf(node) {
  if (node.type === "text") return node.value;
  if (node.tagName === "img") return node.properties.alt || "";
  return (node.children || []).map(textOf).join("");
}

function outlineContent(node) {
  if (node.type === "text") return [node];
  if (node.tagName === "img") return [{ type: "text", value: node.properties.alt || "" }];
  if (node.tagName === "span" && node.properties.className?.includes("katex")) return [node];
  return (node.children || []).flatMap(outlineContent);
}

function titleKey(value) {
  return value.trim().replace(/^ChatGPT\s*-\s*/i, "").replace(/[\s_]+/g, " ").toLowerCase();
}

const numberedSection = /^(?:[一二三四五六七八九十百零〇]+[、．.]|\d+[、．）]|\d+[.)](?:\s|$)|第\s*[\d一二三四五六七八九十百零〇]+\s*[章节部分篇])/u;

function decorateNote({ sourcePath, viewPath, notePages, title, resolveLink }) {
  return (tree, file) => {
    const slugger = new GithubSlugger();
    const leading = tree.children.find(node => node.type === "element");
    const firstHeading = leading?.tagName === "h1" ? textOf(leading).trim() : "";
    const topHeadings = tree.children.filter(node => node.tagName === "h1");
    const headingTitle = firstHeading && !numberedSection.test(firstHeading)
      && (topHeadings.length === 1 || titleKey(firstHeading) === titleKey(title)) ? firstHeading : "";
    const hasChapterHeadings = topHeadings.length > (headingTitle ? 1 : 0);
    const headings = [];
    let mathCount = 0;
    slugger.slug("footnote-label");
    slugger.slug("note-reader-body");

    function visit(node, inFlow = false) {
      if (node.type === "element") {
        const classes = node.properties.className;
        if (Array.isArray(classes) && classes.some(name =>
          name === "math-inline" || name === "math-display" || name === "language-math")) mathCount++;
        // Exported notes sometimes use single-line delimiters for numbered equations.
        if (Array.isArray(classes) && classes.includes("math-inline") && /(?<!\\)\\tag\*?\s*\{/.test(textOf(node))) {
          node.properties.className = classes.map(name => name === "math-inline" ? "math-display" : name);
        }
        if (/^h[1-6]$/.test(node.tagName)) {
          const heading = textOf(node).trim();
          node.properties.id ||= slugger.slug(slug(heading) ? heading : "section");
          node.properties.tabIndex = -1;
          if (node !== leading || !headingTitle) {
            const level = Number(node.tagName[1]);
            node.tagName = `h${Math.min(6, level + Number(hasChapterHeadings))}`;
            if (inFlow && heading) headings.push({ level, node, id: node.properties.id });
          }
        }

        const key = node.tagName === "a" ? "href" : node.tagName === "img" ? "src" : null;
        if (key && typeof node.properties[key] === "string") {
          const url = resolveLink
            ? resolveLink(node.properties[key], key === "src")
            : linkFromNote(node.properties[key], sourcePath, viewPath, notePages, key === "src");
          if (url === undefined) delete node.properties[key];
          else node.properties[key] = url;
        }
        if (node.tagName === "img") {
          node.properties.loading = "lazy";
          node.properties.decoding = "async";
        }
      }

      if (!node.children) return;
      for (const [index, child] of node.children.entries()) {
        visit(child, node === tree);
        if (child.tagName === "table") {
          node.children[index] = {
            type: "element",
            tagName: "div",
            properties: { className: ["note-table"], tabIndex: 0, role: "region", ariaLabel: "表格" },
            children: [child],
          };
        }
      }
    }

    visit(tree);
    file.data.title = headingTitle || title;
    file.data.titleHeading = headingTitle ? leading : {
      type: "element",
      tagName: "h1",
      properties: { id: slugger.slug(slug(title) ? title : "note-title"), tabIndex: -1 },
      children: [{ type: "text", value: title }],
    };
    file.data.headings = headings;
    file.data.mathCount = mathCount;
  };
}

function renderNoteMath() {
  const options = {
    trust: false,
    strict: (code) => code === "unicodeTextInMathMode" ? "ignore" : "warn",
  };
  const standard = rehypeKatex(options);
  const compact = rehypeKatex({ ...options, output: "mathml" });
  // Formula-heavy documents otherwise carry both a MathML tree and a visual HTML tree.
  return (tree, file) => (file.data.mathCount >= 500 ? compact : standard)(tree, file);
}

function extractTitleHeading() {
  return (tree, file) => {
    const headingIndex = tree.children.indexOf(file.data.titleHeading);
    if (headingIndex !== -1) tree.children.splice(headingIndex, 1);
  };
}

function partitionLongNote() {
  return (tree) => {
    const blocks = tree.children.filter(node => node.type === "element");
    if (blocks.length < 100) return;

    const groups = [];
    let children = [];
    let lines = 0;
    let count = 0;
    function flush() {
      if (!children.length) return;
      groups.push({
        type: "element", tagName: "div",
        properties: {
          dataNoteChunk: "",
          style: `--note-chunk-estimate:${Math.max(8, Math.round(lines * 1.9))}em`,
        },
        children,
      });
      children = [];
      lines = 0;
      count = 0;
    }
    for (const block of tree.children) {
      if (block.type === "element") {
        if (count >= 20 || (count >= 7 && /^h[2-4]$/.test(block.tagName))) flush();
        const sourceLines = block.position ? block.position.end.line - block.position.start.line + 1 : 1;
        lines += Math.min(85, sourceLines) + 1;
        count++;
      }
      children.push(block);
    }
    flush();
    tree.children = groups;
  };
}

function escapeHtml(value) {
  return value.replace(/[&<>"']/g, character => ({
    "&": "&amp;", "<": "&lt;", ">": "&gt;", '"': "&quot;", "'": "&#39;",
  })[character]);
}

function renderToc(headings) {
  if (!headings.length) return "";

  const top = { level: 0, children: [] };
  const parents = [top];
  for (const heading of headings) {
    while (parents.at(-1).level >= heading.level) parents.pop();
    const item = { ...heading, children: [] };
    parents.at(-1).children.push(item);
    parents.push(item);
  }

  function renderList(items) {
    if (!items.length) return "";
    return `<ul>${items.map(({ labelHtml, id, children }) =>
      `<li><a href="#${escapeHtml(encodeURIComponent(id))}">${labelHtml}</a>${renderList(children)}</li>`
    ).join("")}</ul>`;
  }

  return `
    <aside class="note-toc">
      <details id="readerContents" data-reader-toc open>
        <summary><span class="note-toc-mark" aria-hidden="true">≡</span> 文章目录</summary>
        <nav aria-label="文章目录">${renderList(top.children)}</nav>
      </details>
    </aside>`;
}

export function renderPrivateReading({ heading, outline, body, format }) {
  return `
    <header class="note-masthead">
      <a href="./private.html">← 保密笔记</a>
      ${heading}
      <div class="note-metadata"><span class="note-format">${format}</span></div>
    </header>
    <div class="note-reader-grid">
      ${renderToc(outline)}
      <article class="article-content" id="note-reader-body" tabindex="-1">${body}</article>
    </div>`;
}

export async function renderNote({ sourcePath, viewPath, markdown, notePages, lastModified, category, resolveLink }) {
  const processor = unified()
    .use(remarkParse)
    .use(remarkGfm)
    .use(remarkMath)
    .use(remarkRehype)
    .use(decorateNote, { sourcePath, viewPath, notePages, title: path.basename(sourcePath, path.extname(sourcePath)), resolveLink })
    .use(renderNoteMath)
    .use(extractTitleHeading)
    .use(partitionLongNote)
    .use(rehypeStringify);
  const file = await processor.process({ value: markdown, path: sourcePath });
  const heading = processor.stringify({ type: "root", children: [file.data.titleHeading] });
  const outline = file.data.headings.map(({ level, node, id }) => ({
    level,
    id,
    labelHtml: processor.stringify({ type: "root", children: outlineContent(node) }),
  }));
  if (resolveLink) return renderPrivateReading({ heading, outline, body: String(file), format: "Markdown" });
  const homeUrl = relativeUrl(viewPath, "index.html");
  const archiveUrl = relativeUrl(viewPath, "archive.html");
  const folder = category ?? sourcePath.split("/").slice(0, -1).join("/");
  const folderLink = folder
    ? `<li><a href="${archiveUrl}?dir=${encodeURIComponent(folder)}">${escapeHtml(folder)}</a></li>` : "";
  const date = lastModified && new Date(lastModified);
  const updated = date && Number.isFinite(date.getTime())
    ? `<span>更新于 <time datetime="${escapeHtml(lastModified)}">${dateFormat.format(date)}</time></span>` : "";

  return `<!doctype html>
<html lang="zh-CN" class="note-reading-page" data-theme="dark">
<head>
  <meta charset="utf-8">
  <meta name="viewport" content="width=device-width, initial-scale=1">
  <title>${escapeHtml(file.data.title)} · 夜读笔记</title>
  <link rel="stylesheet" href="${relativeUrl(viewPath, "style.css")}?v=reading-polish">
  <link rel="stylesheet" href="${relativeUrl(viewPath, "assets/katex/katex.min.css")}">
  <link rel="stylesheet" href="${relativeUrl(viewPath, "article.css")}?v=chapter-history">
  <link rel="stylesheet" href="${relativeUrl(viewPath, "effects.css")}?v=reading-polish">
  <script type="module" src="${relativeUrl(viewPath, "reader.js")}?v=chapter-history"></script>
  <script type="module" src="${relativeUrl(viewPath, "effects.js")}?v=reading-polish"></script>
</head>
<body class="article-page">
  <a class="skip-link" href="#note-reader-body">跳到正文</a>
  <div class="note-progress" data-reading-progress aria-hidden="true"></div>
  <div class="chapter-fade" aria-hidden="true"></div>
  <div class="chapter-landing" aria-hidden="true"></div>
  <header class="site-header article-nav">
    <a class="brand" href="${homeUrl}" aria-label="夜读笔记首页">
      <span class="brand-mark" aria-hidden="true">✦</span>
      <span>夜读笔记</span>
    </a>
    <nav class="site-nav" aria-label="主导航">
      <a href="${homeUrl}">首页</a>
      <a href="${archiveUrl}">档案</a>
    </nav>
    <div class="header-tools">
      <label class="theme-control">
        <span aria-hidden="true">◐</span>
        <select id="themeSelect" aria-label="外观">
          <option value="auto">自动</option>
          <option value="light">浅色</option>
          <option value="dark" selected>深色</option>
        </select>
      </label>
    </div>
  </header>
  <main class="site-main note-reader">
    <header class="note-masthead">
      <nav class="note-breadcrumb" aria-label="路径">
        <ol><li><a href="${archiveUrl}">笔记档案</a></li>${folderLink}</ol>
      </nav>
      ${heading}
      <div class="note-metadata">
        <span class="note-format">Markdown</span>
        ${updated}
        <a class="note-source" href="${relativeUrl(viewPath, sourcePath)}">原始 Markdown <span aria-hidden="true">↗</span></a>
      </div>
      <div class="note-orbit" aria-hidden="true"><i></i><b>✦</b><span>·</span></div>
    </header>
    <div class="note-reader-grid">
      ${renderToc(outline)}
      <article class="article-content" id="note-reader-body" tabindex="-1">${String(file)}</article>
    </div>
    <footer class="note-reader-footer"><a href="${archiveUrl}">← 返回档案</a></footer>
  </main>
</body>
</html>
`;
}
