import { initializeTheme } from "./theme.js";

const surface = document.getElementById("htmlNoteSurface");
const status = document.getElementById("htmlNoteStatus");
const template = document.getElementById("htmlNoteFrame");
const original = document.getElementById("htmlNoteOriginal");
const sourceUrl = new URL(original.href);
const stylesheetUrl = new URL("./html-view.css", import.meta.url).href;
const frame = template.content.firstElementChild.cloneNode();
const themeMessage = "notebook-html-note-theme";

sourceUrl.search = location.search;
sourceUrl.hash = location.hash;
original.href = sourceUrl.href;
initializeTheme();

function escapeAttribute(value) {
  return value.replaceAll("&", "&amp;").replaceAll('"', "&quot;");
}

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
