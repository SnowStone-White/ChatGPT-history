import { initializeTheme } from "./theme.js";

initializeTheme();

const progress = document.querySelector("[data-reading-progress]");
const outline = document.querySelector("[data-reader-toc]");
const outlineNav = outline?.querySelector("nav");
const sections = outlineNav
  ? Array.from(outlineNav.querySelectorAll("a[href^='#']"), link => ({
    link,
    heading: document.getElementById(decodeURIComponent(link.hash.slice(1))),
  })).filter(section => section.heading)
  : [];
const sectionsByHash = new Map(sections.map(section => [section.link.hash, section]));
const chunksByElement = new Map(Array.from(document.querySelectorAll(".article-content > [data-note-chunk]"),
  element => [element, { element, sections: [] }]));
const chunks = [...chunksByElement.values()];
for (const section of sections) {
  chunksByElement.get(section.heading.closest("[data-note-chunk]"))?.sections.push(section);
}
let previousSection;
for (const chunk of chunks) {
  chunk.previous = previousSection;
  previousSection = chunk.sections.at(-1) ?? previousSection;
}

let maxScroll = 0;
let activeLink;
let frame = 0;
let needsMeasure = true;
let readingChunk = -1;
let lastProgress = -1;
let linkedSection;
let linkedChunk;
let alignmentAttempts = 0;
let pendingChapter;

function selectFragment() {
  const section = sectionsByHash.get(location.hash);
  if (section !== linkedSection) {
    linkedSection?.heading.removeAttribute("data-reader-target");
    section?.heading.setAttribute("data-reader-target", "");
  }
  linkedSection = section;
  linkedChunk = linkedSection?.heading.closest("[data-note-chunk]");
  if (pendingChapter !== linkedSection) pendingChapter = undefined;
  scheduleUpdate();
}

function alignLinkedHeading() {
  alignmentAttempts = linkedChunk ? 3 : 0;
  if (alignmentAttempts) scheduleUpdate();
}

function lastBeforeIndex(items, line, position) {
  let start = 0;
  let end = items.length;
  while (start < end) {
    const middle = Math.floor((start + end) / 2);
    if (position(items[middle]) <= line) start = middle + 1;
    else end = middle;
  }
  return start - 1;
}

function chunkAt(line) {
  const current = chunks[readingChunk];
  const next = chunks[readingChunk + 1];
  if (current && current.element.getBoundingClientRect().top <= line
      && (!next || next.element.getBoundingClientRect().top > line)) return current;
  readingChunk = lastBeforeIndex(chunks, line, group => group.element.getBoundingClientRect().top);
  return chunks[readingChunk];
}

function updateReader() {
  frame = 0;
  let linkedBounds;
  if (alignmentAttempts && linkedSection.link.hash === location.hash) {
    linkedBounds = linkedSection.heading.getBoundingClientRect();
    if (linkedBounds.top < 0 || linkedBounds.top >= innerHeight) {
      // Newly visible chunks may change height after the browser's fragment jump.
      linkedSection.heading.scrollIntoView({ block: "start", behavior: "instant" });
      alignmentAttempts--;
      scheduleUpdate();
      return;
    }
  }
  alignmentAttempts = 0;

  const y = window.scrollY;
  if (needsMeasure) {
    maxScroll = document.documentElement.scrollHeight - window.innerHeight;
    if (!chunks.length) {
      for (const section of sections) section.top = section.heading.getBoundingClientRect().top + y;
    }
    needsMeasure = false;
  }

  const atBottom = maxScroll > 0 && y >= maxScroll - 2;
  const readingLine = atBottom ? window.innerHeight : Math.min(window.innerHeight / 4, 160);
  let section;
  if (chunks.length) {
    // Reading the boxes of hidden headings would force layout of skipped content.
    const chunk = chunkAt(readingLine);
    if (chunk) {
      const index = lastBeforeIndex(chunk.sections, readingLine, entry => entry.heading.getBoundingClientRect().top);
      section = chunk.sections[index] ?? chunk.previous;
    }
  } else {
    section = sections[lastBeforeIndex(sections, y + readingLine, entry => entry.top)];
  }
  // A linked heading near the end may land below the usual reading line.
  if (linkedSection && section !== linkedSection) {
    const box = linkedChunk?.getBoundingClientRect();
    if (!box || (box.bottom > 0 && box.top < innerHeight)) {
      const heading = linkedBounds ??= linkedSection.heading.getBoundingClientRect();
      if (heading.height > 0 && heading.bottom > 0 && heading.top < innerHeight) section = linkedSection;
    }
  }
  const nextLink = section?.link;
  let outlineScroll;
  if (nextLink && nextLink !== activeLink && outline.open && !outline.contains(document.activeElement)) {
    const top = nextLink.offsetTop;
    const bottom = top + nextLink.offsetHeight;
    const visibleTop = outlineNav.scrollTop;
    const height = outlineNav.clientHeight;
    if (top < visibleTop) outlineScroll = top;
    else if (bottom > visibleTop + height) outlineScroll = bottom - height;
  }
  if (pendingChapter && pendingChapter === linkedSection) {
    const { left, top, bottom, width, height } = linkedBounds ?? pendingChapter.heading.getBoundingClientRect();
    pendingChapter = undefined;
    if (height > 0 && bottom > 0 && top < innerHeight) {
      document.dispatchEvent(new CustomEvent("notebook-chapter-landed", { detail: { left, top, width, height } }));
    }
  }
  if (progress) {
    const value = maxScroll > 0 ? Math.round(1000 * Math.min(1, Math.max(0, y / maxScroll))) : 0;
    if (value !== lastProgress) {
      lastProgress = value;
      progress.style.transform = `scaleX(${value / 1000})`;
    }
  }
  if (nextLink === activeLink) return;
  activeLink?.removeAttribute("aria-current");
  activeLink = nextLink;
  activeLink?.setAttribute("aria-current", "location");
  if (outlineScroll !== undefined) outlineNav.scrollTop = outlineScroll;
}

function scheduleUpdate() {
  if (!frame) frame = requestAnimationFrame(updateReader);
}

function refreshPositions() {
  needsMeasure = true;
  scheduleUpdate();
}

if (outline) {
  const wide = matchMedia("(min-width: 901px)");
  const setOutlineMode = () => { outline.open = wide.matches; };
  setOutlineMode();
  wide.addEventListener("change", setOutlineMode);
  outline.addEventListener("click", event => {
    const link = event.target.closest("a[href^='#']");
    if (!link || event.defaultPrevented || event.button !== 0
        || event.metaKey || event.ctrlKey || event.altKey || event.shiftKey) return;
    const section = sectionsByHash.get(link.hash);
    if (section?.link !== link) return;
    event.preventDefault();
    if (!wide.matches) outline.open = false;
    // Keep chapter URLs shareable without adding an entry to Back or Forward.
    if (link.hash !== location.hash) history.replaceState(history.state, "", link.hash);
    pendingChapter = section;
    selectFragment();
    section.heading.scrollIntoView({ block: "start", behavior: "instant" });
    section.heading.focus({ preventScroll: true });
    alignLinkedHeading();
  });
}

window.addEventListener("scroll", scheduleUpdate, { passive: true });
window.addEventListener("hashchange", () => {
  selectFragment();
  alignLinkedHeading();
});
window.addEventListener("resize", refreshPositions);
window.addEventListener("pageshow", refreshPositions);
if (typeof ResizeObserver === "function") {
  const observer = new ResizeObserver(refreshPositions);
  observer.observe(document.body);
}
// Different lazy image sizes can move nearby headings while leaving total height unchanged.
document.addEventListener("load", event => {
  if (event.target instanceof HTMLImageElement) refreshPositions();
}, true);
selectFragment();
if (performance.getEntriesByType("navigation")[0]?.type === "navigate") alignLinkedHeading();
