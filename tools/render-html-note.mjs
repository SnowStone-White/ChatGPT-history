import path from "node:path";

function escapeHtml(value) {
  return String(value).replace(/[&<>"']/g, (character) => ({
    "&": "&amp;", "<": "&lt;", ">": "&gt;", '"': "&quot;", "'": "&#39;",
  })[character]);
}

function relativeUrl(viewPath, target) {
  return path.posix.relative(path.posix.dirname(viewPath), target)
    .split("/").map(encodeURIComponent).join("/");
}

function isChatExport(originalHtml) {
  const head = originalHtml.slice(0, 65536).match(/<head\b[^>]*>([\s\S]*?)<\/head\s*>/i)?.[1];
  return Boolean(head && !/<base\b/i.test(head)
    && [".notice-box", ".bubble-user", ".bubble-gpt", ".code-wrapper", "#lightbox"]
      .every((selector) => head.includes(selector)));
}

export function renderHtmlNote({ sourcePath, viewPath, originalHtml, downloadPath }) {
  const url = (target) => escapeHtml(relativeUrl(viewPath, target));
  const original = url(sourcePath);
  const title = escapeHtml(path.posix.basename(sourcePath, path.posix.extname(sourcePath)));
  const enhanced = isChatExport(originalHtml) ? " data-chat-export" : "";
  const iframe = `<iframe class="html-note-frame" title="${title}" sandbox="allow-scripts allow-popups" referrerpolicy="no-referrer"`;

  return `<!doctype html>
<html lang="zh-CN" class="note-reading-page" data-theme="dark">
<head>
  <meta charset="utf-8">
  <meta name="viewport" content="width=device-width, initial-scale=1">
  <title>${title} · 夜读笔记</title>
  <link rel="stylesheet" href="${url("style.css")}?v=reading-polish">
  <link rel="stylesheet" href="${url("html-view.css")}?v=site-performance" data-html-note-styles>
  <link rel="stylesheet" href="${url("assets/katex/katex.min.css")}">
  <link rel="stylesheet" href="${url("effects.css")}?v=reading-polish">
  <script type="module" src="${url("html-view.js")}?v=reading-polish"></script>
  <script type="module" src="${url("effects.js")}?v=reading-polish"></script>
</head>
<body class="html-note-reader">
  <a class="skip-link" href="#htmlNoteTitle">跳到笔记</a>
  <header class="site-header html-note-header">
    <a class="brand" href="${url("index.html")}" aria-label="夜读笔记首页">
      <span class="brand-mark" aria-hidden="true">✦</span>
      <span>夜读笔记</span>
    </a>
    <nav class="site-nav" aria-label="主导航">
      <a href="${url("index.html")}">首页</a>
      <a href="${url("archive.html")}">档案</a>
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
  <main class="html-note-main" aria-labelledby="htmlNoteTitle">
    <div class="html-note-intro">
      <div>
        <p class="html-note-kind">HTML 笔记</p>
        <h1 id="htmlNoteTitle" tabindex="-1">${title}</h1>
      </div>
      <a class="html-note-original" id="htmlNoteOriginal" href="${url(downloadPath)}" data-source-base="${original}" download="${escapeHtml(path.posix.basename(sourcePath))}">下载原始 HTML <span aria-hidden="true">↓</span></a>
    </div>
    <div class="html-note-layout">
      <details class="html-note-toc" id="readerContents" data-html-toc hidden>
        <summary>文章目录</summary>
        <ol aria-label="章节"></ol>
      </details>
      <div class="html-note-surface" id="htmlNoteSurface"${enhanced}>
      <div class="chapter-fade" aria-hidden="true"></div>
      <div class="chapter-landing" aria-hidden="true"></div>
      <p class="html-note-status" id="htmlNoteStatus" role="status">正在载入 HTML 笔记…</p>
      <template id="htmlNoteFrame">${iframe}></iframe></template>
      <noscript>
        <style>#htmlNoteStatus { display: none; }</style>
        <p class="html-note-status">启用 JavaScript 可在站内阅读，或下载上方的原始 HTML。</p>
      </noscript>
      </div>
    </div>
  </main>
</body>
</html>
`;
}
