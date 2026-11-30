import { initializeTheme } from "./theme.js";

const surface = document.getElementById("htmlNoteSurface");
const status = document.getElementById("htmlNoteStatus");
const template = document.getElementById("htmlNoteFrame");
const original = document.getElementById("htmlNoteOriginal");
const sourceUrl = new URL(original.href);
const stylesheetUrl = new URL("./html-view.css?v=reading-1", import.meta.url).href;
const frame = template.content.firstElementChild.cloneNode();
const themeMessage = "notebook-html-note-theme";
const readingMessage = "notebook-html-note-reading";
const outline = document.querySelector("[data-html-toc]");
const outlineList = outline.querySelector("ol");
let frameNavigationEnabled = false;

sourceUrl.search = location.search;
sourceUrl.hash = location.hash;
original.href = sourceUrl.href;
initializeTheme();

function escapeAttribute(value) {
  return value.replaceAll("&", "&amp;").replaceAll('"', "&quot;");
}

// This function runs inside the opaque-origin iframe. It exposes only navigation state.
function installFrameNavigation(channel) {
  const sections = [...document.querySelectorAll(".bubble-user, .bubble-gpt :is(h1,h2,h3,h4)")]
    .map((element) => ({ element, label: element.textContent.trim().replace(/\s+/g, " ").slice(0, 76) }))
    .filter(({ label }) => label).slice(0, 250);
  const send = (event, payload) => parent.postMessage({ type: channel, event, ...payload }, "*");
  send("outline", { labels: sections.map(({ label }) => label) });
  let scheduled = false;
  let geometryDirty = true;
  let distance = 0;
  let lastPercent = -1;
  let lastActive = -2;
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
      const line = top + (progress >= .998 ? innerHeight : 120);
      let left = 0;
      let right = sections.length;
      while (left < right) {
        const middle = Math.floor((left + right) / 2);
        if (sections[middle].top <= line) left = middle + 1;
        else right = middle;
      }
      if (percent !== lastPercent || left - 1 !== lastActive) {
        lastPercent = percent;
        lastActive = left - 1;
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
    if (event.button === 0 && event.pointerType === "mouse") send("click", { x: event.clientX, y: event.clientY });
  }, { passive: true });
  addEventListener("message", (event) => {
    if (event.source !== parent || event.data?.type !== channel) return;
    const behavior = event.data.animated && !matchMedia("(prefers-reduced-motion: reduce)").matches ? "smooth" : "instant";
    if (event.data.event === "top") scrollTo({ top: 0, behavior });
    if (event.data.event === "chapter" && Number.isInteger(event.data.index)) {
      const heading = sections[event.data.index]?.element;
      if (heading) scrollTo({ top: scrollY + heading.getBoundingClientRect().top - 12, behavior });
    }
  });
  schedule();
}

function renderOutline(labels) {
  outlineList.replaceChildren(...[...labels.slice(0, 250).entries()]
    .filter(([, label]) => typeof label === "string")
    .map(([index, label]) => {
      const item = document.createElement("li");
      const button = document.createElement("button");
      button.type = "button";
      button.textContent = label.slice(0, 76);
      button.dataset.chapter = String(index);
      item.append(button);
      return item;
    }));
  outline.open = matchMedia("(min-width: 901px)").matches;
  outline.hidden = !outlineList.childElementCount;
}

window.addEventListener("message", (event) => {
  if (!frameNavigationEnabled || event.source !== frame.contentWindow || event.origin !== "null" || event.data?.type !== readingMessage) return;
  const data = event.data;
  if (data.event === "outline" && Array.isArray(data.labels)) renderOutline(data.labels);
  if (data.event === "progress" && Number.isFinite(data.progress)) {
    document.dispatchEvent(new CustomEvent("notebook-frame-progress", { detail: Math.max(0, Math.min(1, data.progress)) }));
    const active = Number.isInteger(data.active) ? outlineList.children[data.active]?.firstElementChild : null;
    if (active?.getAttribute("aria-current") !== "location") {
      outlineList.querySelector("[aria-current]")?.removeAttribute("aria-current");
      active?.setAttribute("aria-current", "location");
    }
  }
  if (data.event === "click" && Number.isFinite(data.x) && Number.isFinite(data.y)) {
    const bounds = frame.getBoundingClientRect();
    if (data.x < 0 || data.y < 0 || data.x > bounds.width || data.y > bounds.height) return;
    document.dispatchEvent(new CustomEvent("notebook-frame-click", { detail: {
      button: 0, pointerType: "mouse", clientX: bounds.left + data.x, clientY: bounds.top + data.y,
    } }));
  }
});

outlineList.addEventListener("click", (event) => {
  const button = event.target.closest("[data-chapter]");
  if (!button) return;
  const animated = document.documentElement.dataset.effects === "on";
  frame.contentWindow?.postMessage({ type: readingMessage, event: "chapter", animated, index: Number(button.dataset.chapter) }, "*");
  if (!matchMedia("(min-width: 901px)").matches) {
    outline.open = false;
    outline.querySelector("summary").focus({ preventScroll: true });
  }
});

document.addEventListener("notebook-frame-top", (event) => {
  frame.contentWindow?.postMessage({ type: readingMessage, event: "top", animated: event.detail }, "*");
});

function createThemedDocument(source, themeStyles) {
  const head = source.slice(0, 65536).match(/(<head\b[^>]*>)([\s\S]*?)(<\/head\s*>)/i);
  if (!head || /<base\b/i.test(head[2]) || !head[2].includes(".bubble-gpt")) return null;

  const base = escapeAttribute(sourceUrl.href);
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
  let themedPage;
  if (surface.hasAttribute("data-chat-export") && !sourceUrl.hash) {
    try {
      const response = await fetch(sourceUrl);
      const stylesheet = Array.from(document.styleSheets).find(({ href }) => href === stylesheetUrl);
      const themeRules = Array.from(stylesheet?.cssRules ?? [], (rule) => rule.cssText).join("\n");
      if (response.ok && themeRules) themedPage = createThemedDocument(await response.text(), themeRules);
    } catch {
      // The direct URL remains available if the enhanced reader cannot fetch the export.
    }
  }

  if (themedPage) {
    frameNavigationEnabled = true;
    frame.allow = "clipboard-write *";
    frame.srcdoc = themedPage;
    document.addEventListener("notebook-theme-change", syncTheme);
  } else {
    frame.src = sourceUrl.href;
  }

  frame.addEventListener("load", () => {
    surface.dataset.ready = "";
    status.hidden = true;
    if (themedPage) syncTheme();
  }, { once: true });
  surface.append(frame);
}

showNote();
