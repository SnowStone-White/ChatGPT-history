import { initializeTheme } from "./theme.js";

const surface = document.getElementById("htmlNoteSurface");
const status = document.getElementById("htmlNoteStatus");
const template = document.getElementById("htmlNoteFrame");
const original = document.getElementById("htmlNoteOriginal");
const sourceUrl = new URL(original.href);
const sourceBase = new URL(original.dataset.sourceBase, location.href);
const frame = template.content.firstElementChild.cloneNode();
const themeMessage = "notebook-html-note-theme";
const readingMessage = "notebook-html-note-reading";
const outline = document.querySelector("[data-html-toc]");
const outlineList = outline.querySelector("ol");
let frameNavigationEnabled = false;
let activeOutlineButton;
let chapterRequest = 0;
let outlineMathObserver;

sourceBase.search = location.search;
sourceBase.hash = location.hash;
initializeTheme();

function escapeAttribute(value) {
  return value.replaceAll("&", "&amp;").replaceAll('"', "&quot;");
}

// This function runs inside the opaque-origin iframe. It exposes only navigation state.
function installFrameNavigation(channel) {
  function readLabel(element) {
    const parts = [];
    let remaining = 76;
    function addText(value) {
      const text = value.replace(/\s+/g, " ").slice(0, remaining);
      if (!text) return;
      if (typeof parts.at(-1) === "string") parts[parts.length - 1] += text;
      else parts.push(text);
      remaining -= text.length;
    }
    function collect(node) {
      if (node.nodeType === Node.TEXT_NODE) {
        addText(node.data);
        return;
      }
      if (node.nodeType !== Node.ELEMENT_NODE
        || node.matches('[hidden], [aria-hidden="true"], svg, script, style, button')) return;
      if (node.matches(".katex")) {
        const tex = node.querySelector('annotation[encoding="application/x-tex"]')?.textContent.trim();
        const text = (node.querySelector(".katex-html")?.textContent || tex || "").trim().slice(0, remaining);
        if (tex && tex.length <= 400) {
          parts.push({ tex, text });
          remaining -= Math.max(1, text.length);
        } else addText(text);
        return;
      }
      if (node.tagName === "BR") addText(" ");
      for (const child of node.childNodes) {
        if (!remaining) break;
        collect(child);
      }
    }
    collect(element);
    return parts;
  }
  const sections = [];
  for (const element of document.querySelectorAll(".bubble-user, .bubble-gpt :is(h1,h2,h3,h4)")) {
    const label = readLabel(element);
    if (label.some(part => typeof part !== "string" || part.trim())) sections.push({ element, label });
    if (sections.length === 250) break;
  }
  const send = (event, payload) => parent.postMessage({ type: channel, event, ...payload }, "*");
  send("outline", { labels: sections.map(({ label }) => label) });
  let scheduled = false;
  let geometryDirty = true;
  let distance = 0;
  let lastPercent = -1;
  let lastActive = -2;
  let pendingChapter;
  let landedChapter;
  function schedule() {
    if (scheduled) return;
    scheduled = true;
    requestAnimationFrame(() => {
      scheduled = false;
      const top = scrollY;
      if (geometryDirty) {
        distance = document.documentElement.scrollHeight - innerHeight;
        for (const section of sections) section.top = section.element.getBoundingClientRect().top + top;
        geometryDirty = false;
      }
      const progress = distance > 0 ? Math.min(1, Math.max(0, top / distance)) : 0;
      const percent = Math.round(progress * 100);
      if (pendingChapter) {
        const { index, request } = pendingChapter;
        const { left, top: headingTop, bottom, width, height } = sections[index].element.getBoundingClientRect();
        pendingChapter = undefined;
        if (height > 0 && bottom > 0 && headingTop < innerHeight) {
          landedChapter = { index, request, top };
          send("chapter-landed", { request, left, top: headingTop, width, height, viewportWidth: innerWidth, viewportHeight: innerHeight });
        }
      }
      if (landedChapter && Math.abs(top - landedChapter.top) > 2) {
        send("chapter-clear", { request: landedChapter.request });
        landedChapter = undefined;
      }
      const line = top + (progress >= .998 ? innerHeight : 120);
      let left = 0;
      let right = sections.length;
      while (left < right) {
        const middle = Math.floor((left + right) / 2);
        if (sections[middle].top <= line) left = middle + 1;
        else right = middle;
      }
      const active = landedChapter?.index ?? (left - 1);
      if (percent !== lastPercent || active !== lastActive) {
        lastPercent = percent;
        lastActive = active;
        send("progress", { progress: percent / 100, active: lastActive });
      }
    });
  }
  function refreshGeometry() {
    geometryDirty = true;
    schedule();
  }
  addEventListener("scroll", schedule, { passive: true });
  addEventListener("resize", refreshGeometry);
  document.addEventListener("load", (event) => {
    if (event.target instanceof HTMLImageElement) refreshGeometry();
  }, true);
  if (typeof ResizeObserver === "function") new ResizeObserver(refreshGeometry).observe(document.body);
  addEventListener("pointerdown", (event) => {
    if (event.button === 0 && event.isPrimary) {
      send("click", { x: event.clientX, y: event.clientY, pointerType: event.pointerType });
    }
  }, { passive: true });
  addEventListener("message", (event) => {
    if (event.source !== parent || event.data?.type !== channel) return;
    const { event: action, index, request } = event.data;
    if (action === "top") {
      pendingChapter = undefined;
      landedChapter = undefined;
      scrollTo({ top: 0, behavior: "instant" });
      schedule();
    }
    if (action === "chapter" && Number.isInteger(index) && Number.isInteger(request)) {
      const section = sections[index];
      if (!section) return;
      landedChapter = undefined;
      pendingChapter = { index, request };
      const top = scrollY + section.element.getBoundingClientRect().top;
      scrollTo({ top: top - 18, behavior: "instant" });
      schedule();
    }
  });
  schedule();
}

async function typesetOutlineMath(formulas) {
  // The frame supplies text and TeX only. Keep its markup out of the parent.
  const { default: katex } = await import("./assets/katex/katex.mjs");
  for (let start = 0; start < formulas.length; start += 12) {
    for (const { element, tex } of formulas.slice(start, start + 12)) {
      if (!element.isConnected) return;
      try {
        katex.render(tex, element, { trust: false, maxSize: 8, maxExpand: 250, strict: "ignore" });
      } catch {
        // If an export used a custom macro, keep its visible formula text.
      }
    }
    if (start + 12 < formulas.length) await new Promise(resolve => setTimeout(resolve, 0));
  }
}

function typesetVisibleOutlineMath(formulas) {
  outlineMathObserver?.disconnect();
  if (!formulas.length) return;
  const render = (visible) => {
    if (visible.length) typesetOutlineMath(visible).catch(() => { /* Keep the visible fallback text. */ });
  };
  if (typeof IntersectionObserver !== "function") {
    render(formulas);
    return;
  }
  const pending = new Map(formulas.map((formula) => [formula.element, formula]));
  outlineMathObserver = new IntersectionObserver((entries, observer) => {
    const visible = [];
    for (const { target, isIntersecting } of entries) {
      if (!isIntersecting || !pending.has(target)) continue;
      visible.push(pending.get(target));
      pending.delete(target);
      observer.unobserve(target);
    }
    if (!pending.size) observer.disconnect();
    render(visible);
  }, { root: outlineList, rootMargin: "144px 0px" });
  for (const element of pending.keys()) outlineMathObserver.observe(element);
}

function renderOutline(labels) {
  const formulas = [];
  outlineList.replaceChildren(...[...labels.slice(0, 250).entries()]
    .filter(([, label]) => Array.isArray(label))
    .map(([index, label]) => {
      const item = document.createElement("li");
      const button = document.createElement("button");
      button.type = "button";
      for (const part of label.slice(0, 24)) {
        if (typeof part === "string") {
          button.append(part.slice(0, 76));
        } else if (typeof part?.tex === "string" && part.tex.length <= 400 && typeof part.text === "string") {
          const element = document.createElement("span");
          element.textContent = part.text.slice(0, 76);
          button.append(element);
          formulas.push({ element, tex: part.tex });
        }
      }
      button.dataset.chapter = String(index);
      item.append(button);
      return item;
    }));
  outline.open = matchMedia("(min-width: 901px)").matches;
  outline.hidden = !outlineList.childElementCount;
  typesetVisibleOutlineMath(formulas);
}

window.addEventListener("message", (event) => {
  if (!frameNavigationEnabled || event.source !== frame.contentWindow || event.origin !== "null" || event.data?.type !== readingMessage) return;
  const data = event.data;
  if (data.event === "outline" && Array.isArray(data.labels)) renderOutline(data.labels);
  if (data.request === chapterRequest && chapterRequest > 0) {
    if (data.event === "chapter-landed") {
      document.dispatchEvent(new CustomEvent("notebook-chapter-landed", {
        detail: { left: data.left, top: data.top, width: data.width, height: data.height, viewportWidth: data.viewportWidth, viewportHeight: data.viewportHeight },
      }));
    } else if (data.event === "chapter-clear") {
      document.dispatchEvent(new Event("notebook-chapter-clear"));
    }
  }
  if (data.event === "progress" && Number.isFinite(data.progress)) {
    document.dispatchEvent(new CustomEvent("notebook-frame-progress", { detail: Math.max(0, Math.min(1, data.progress)) }));
    const active = Number.isInteger(data.active) ? outlineList.children[data.active]?.firstElementChild : null;
    if (active !== activeOutlineButton) {
      activeOutlineButton?.removeAttribute("aria-current");
      active?.setAttribute("aria-current", "location");
      activeOutlineButton = active;
    }
  }
  if (data.event === "click" && Number.isFinite(data.x) && Number.isFinite(data.y)
      && ["mouse", "touch", "pen"].includes(data.pointerType)) {
    const bounds = frame.getBoundingClientRect();
    if (data.x < 0 || data.y < 0 || data.x > bounds.width || data.y > bounds.height) return;
    document.dispatchEvent(new CustomEvent("notebook-frame-click", { detail: {
      button: 0, pointerType: data.pointerType, clientX: bounds.left + data.x, clientY: bounds.top + data.y,
    } }));
  }
});

const wideOutline = matchMedia("(min-width: 901px)");
wideOutline.addEventListener("change", () => { outline.open = wideOutline.matches && !outline.hidden; });

outlineList.addEventListener("click", (event) => {
  const button = event.target.closest("[data-chapter]");
  if (!button) return;
  document.dispatchEvent(new Event("notebook-chapter-clear"));
  frame.contentWindow?.postMessage({
    type: readingMessage, event: "chapter", index: Number(button.dataset.chapter), request: ++chapterRequest,
  }, "*");
  if (!wideOutline.matches) {
    outline.open = false;
    document.querySelector(".reading-tools button")?.focus({ preventScroll: true });
  }
});

document.addEventListener("notebook-frame-top", () => {
  chapterRequest++;
  frame.contentWindow?.postMessage({ type: readingMessage, event: "top" }, "*");
});

function createThemedDocument(source, themeStyles) {
  const head = source.slice(0, 65536).match(/(<head\b[^>]*>)([\s\S]*?)(<\/head\s*>)/i);
  if (!head || /<base\b/i.test(head[2]) || !head[2].includes(".bubble-gpt")) return null;

  const base = escapeAttribute(sourceBase.href);
  const viewport = /<meta\b[^>]*\bname=["']?viewport\b/i.test(head[2])
    ? "" : '<meta name="viewport" content="width=device-width, initial-scale=1">';
  const currentTheme = document.documentElement.dataset.theme === "light" ? "light" : "dark";
  const themeScript = `<script>
    (() => {
      const root = document.documentElement;
      root.classList.add("html-note-export");
      root.dataset.notebookTheme = ${JSON.stringify(currentTheme)};
      addEventListener("DOMContentLoaded", () => (${installFrameNavigation.toString()})(${JSON.stringify(readingMessage)}), { once: true });
      addEventListener("message", (event) => {
        if (event.source !== parent || event.data?.type !== ${JSON.stringify(themeMessage)}) return;
        const theme = event.data.theme;
        if (theme === "light" || theme === "dark") root.dataset.notebookTheme = theme;
      });
    })();
  </script>`;
  const [, openHead, headContents, closeHead] = head;
  const adaptedHead = `${openHead}<base href="${base}">${viewport}${themeScript}${headContents}<style>${themeStyles}</style>${closeHead}`;
  return source.slice(0, head.index) + adaptedHead + source.slice(head.index + head[0].length);
}

function syncTheme() {
  frame.contentWindow?.postMessage({
    type: themeMessage,
    theme: document.documentElement.dataset.theme,
  }, "*");
}

async function showNote() {
  let source;
  let themedPage;
  try {
    const response = await fetch(sourceUrl);
    if (!response.ok) throw new Error();
    source = await response.text();
    if (surface.hasAttribute("data-chat-export") && !sourceBase.hash) {
      const stylesheet = document.querySelector("[data-html-note-styles]")?.sheet;
      const themeRules = Array.from(stylesheet?.cssRules ?? [], (rule) => rule.cssText).join("\n");
      if (themeRules) themedPage = createThemedDocument(source, themeRules);
    }
  } catch {
    status.textContent = "暂时无法加载 HTML 笔记，可下载原文件。";
    return;
  }

  const enhanced = Boolean(themedPage);
  const base = `<base href="${escapeAttribute(sourceBase.href)}">`;
  const head = /<head\b[^>]*>/i;
  const page = themedPage ?? (head.test(source) ? source.replace(head, (tag) => tag + base) : base + source);
  const frameUrl = URL.createObjectURL(new Blob([page], { type: "text/html;charset=utf-8" }));
  if (enhanced) {
    frameNavigationEnabled = true;
    frame.allow = "clipboard-write *";
    document.addEventListener("notebook-theme-change", syncTheme);
  }
  window.addEventListener("pagehide", (event) => {
    if (!event.persisted) URL.revokeObjectURL(frameUrl);
  });
  frame.src = frameUrl + (!enhanced ? sourceBase.hash : "");

  frame.addEventListener("load", () => {
    surface.dataset.ready = "";
    status.hidden = true;
    URL.revokeObjectURL(frameUrl);
    if (enhanced) syncTheme();
  }, { once: true });
  surface.append(frame);
}

showNote();
