import { posix as path } from "node:path";
import GithubSlugger from "github-slugger";
import rehypeKatex from "rehype-katex";
import rehypeStringify from "rehype-stringify";
import remarkGfm from "remark-gfm";
import remarkMath from "remark-math";
import remarkParse from "remark-parse";
import remarkRehype from "remark-rehype";
import { unified } from "unified";

const siteRoot = new URL("https://notes.invalid/");
const external = /^[a-z][a-z\d+.-]*:|^\/\//i;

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

function decorateNote({ sourcePath, viewPath, notePages, title }) {
  return (tree, file) => {
    const slugger = new GithubSlugger();
    let headingTitle = "";

    function visit(node) {
      if (node.type === "element") {
        const classes = node.properties.className;
        // Exported notes sometimes use single-line delimiters for numbered equations.
        if (Array.isArray(classes) && classes.includes("math-inline") && /(?<!\\)\\tag\*?\s*\{/.test(textOf(node))) {
          node.properties.className = classes.map(name => name === "math-inline" ? "math-display" : name);
        }
        if (/^h[1-6]$/.test(node.tagName)) {
          const heading = textOf(node).trim();
          node.properties.id = slugger.slug(heading);
          if (node.tagName === "h1" && !headingTitle) headingTitle = heading;
        }

        const key = node.tagName === "a" ? "href" : node.tagName === "img" ? "src" : null;
        if (key && typeof node.properties[key] === "string") {
          const url = linkFromNote(node.properties[key], sourcePath, viewPath, notePages, key === "src");
          if (url === undefined) delete node.properties[key];
          else node.properties[key] = url;
        }
      }

      for (const child of node.children || []) visit(child);
    }

    visit(tree);
    file.data.title = headingTitle || title;
    if (!headingTitle) {
      tree.children.unshift({
        type: "element",
        tagName: "h1",
        properties: { id: slugger.slug(title) },
        children: [{ type: "text", value: title }],
      });
    }
  };
}

function escapeHtml(value) {
  return value.replace(/[&<>"']/g, character => ({
    "&": "&amp;", "<": "&lt;", ">": "&gt;", '"': "&quot;", "'": "&#39;",
  })[character]);
}

export async function renderNote({ sourcePath, viewPath, markdown, notePages }) {
  const file = await unified()
    .use(remarkParse)
    .use(remarkGfm)
    .use(remarkMath)
    .use(remarkRehype)
    .use(decorateNote, { sourcePath, viewPath, notePages, title: path.basename(sourcePath, path.extname(sourcePath)) })
    .use(rehypeKatex, {
      trust: false,
      strict: (code) => code === "unicodeTextInMathMode" ? "ignore" : "warn"
    })
    .use(rehypeStringify)
    .process({ value: markdown, path: sourcePath });

  return `<!doctype html>
<html lang="zh-CN">
<head>
  <meta charset="utf-8">
  <meta name="viewport" content="width=device-width, initial-scale=1">
  <title>${escapeHtml(file.data.title)} · 笔记</title>
  <script>
    try {
      const theme = localStorage.getItem("repo-index-theme-mode");
      if (theme === "dark" || theme === "light") document.documentElement.dataset.theme = theme;
    } catch {}
  </script>
  <link rel="stylesheet" href="${relativeUrl(viewPath, "assets/katex/katex.min.css")}">
  <link rel="stylesheet" href="${relativeUrl(viewPath, "article.css")}">
  <link rel="stylesheet" href="${relativeUrl(viewPath, "effects.css")}">
  <script type="module" src="${relativeUrl(viewPath, "effects.js")}"></script>
</head>
<body>
  <header class="article-nav">
    <nav aria-label="笔记导航">
      <a class="article-home" href="${relativeUrl(viewPath, "index.html")}">← 笔记目录</a>
      <a href="${relativeUrl(viewPath, sourcePath)}">原始 Markdown</a>
    </nav>
  </header>
  <main class="article-content">${String(file)}</main>
</body>
</html>
`;
}
