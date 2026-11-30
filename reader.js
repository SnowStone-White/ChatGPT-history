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

let maxScroll = 0;
let activeLink;
let frame = 0;
let needsMeasure = true;

function updateReader() {
  frame = 0;
  const y = window.scrollY;
  if (needsMeasure) {
    maxScroll = document.documentElement.scrollHeight - window.innerHeight;
    for (const section of sections) section.top = section.heading.getBoundingClientRect().top + y;
    needsMeasure = false;
  }

  if (progress) {
    const fraction = maxScroll > 0 ? Math.min(1, Math.max(0, y / maxScroll)) : 0;
    progress.style.setProperty("--note-progress", fraction);
  }

  // Section positions are measured after layout changes, keeping scroll work small on long notes.
  const atBottom = maxScroll > 0 && y >= maxScroll - 2;
  const readingLine = y + (atBottom ? window.innerHeight : Math.min(window.innerHeight / 4, 160));
  let start = 0;
  let end = sections.length;
  while (start < end) {
    const middle = Math.floor((start + end) / 2);
    if (sections[middle].top <= readingLine) start = middle + 1;
    else end = middle;
  }
  const nextLink = sections[start - 1]?.link;
  if (nextLink === activeLink) return;
  activeLink?.removeAttribute("aria-current");
  activeLink = nextLink;
  activeLink?.setAttribute("aria-current", "location");
  if (!activeLink || !outline.open || outlineNav.contains(document.activeElement)) return;
  const top = activeLink.offsetTop;
  const bottom = top + activeLink.offsetHeight;
  if (top < outlineNav.scrollTop) outlineNav.scrollTop = top;
  if (bottom > outlineNav.scrollTop + outlineNav.clientHeight) outlineNav.scrollTop = bottom - outlineNav.clientHeight;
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
    if (!wide.matches && link && !event.defaultPrevented && event.button === 0
        && !event.metaKey && !event.ctrlKey && !event.altKey && !event.shiftKey) {
      outline.open = false;
    }
  });
}

window.addEventListener("scroll", scheduleUpdate, { passive: true });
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
scheduleUpdate();
