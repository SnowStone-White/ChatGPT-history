const effectsKey = "night-archive-effects";
const mascotKey = "night-archive-mascot";
const sparkColors = ["#cab9ff", "#b8e3ff", "#ffe2a3", "#f7c8e8"];

function readSetting(key) {
  try {
    return localStorage.getItem(key);
  } catch {
    return null;
  }
}

function writeSetting(key, value) {
  try {
    localStorage.setItem(key, value);
  } catch {
    // The current control state still works if storage is unavailable.
  }
}

export function pupilOffset(pointer, eye, pupil) {
  const dx = pointer.x - (eye.left + eye.width / 2);
  const dy = pointer.y - (eye.top + eye.height / 2);
  const distance = Math.max(82, Math.hypot(dx, dy));
  const radiusX = Math.max(0, eye.width - pupil.width) * 0.42;
  // The eyelid clips the top and bottom of the iris during small vertical movements.
  const radiusY = Math.max(eye.height * 0.11, (eye.height - pupil.height) * 0.42);

  return { x: dx / distance * radiusX, y: dy / distance * radiusY };
}

function setPosition(element, prefix, x, y) {
  element.style.setProperty(prefix + "-x", x.toFixed(2) + "px");
  element.style.setProperty(prefix + "-y", y.toFixed(2) + "px");
}

function heroOffset(pointer, bounds) {
  if (!bounds.width || !bounds.height || pointer.x < bounds.left || pointer.x > bounds.right
      || pointer.y < bounds.top || pointer.y > bounds.bottom) return { x: 0, y: 0 };
  return {
    x: (0.5 - (pointer.x - bounds.left) / bounds.width) * 12,
    y: (0.5 - (pointer.y - bounds.top) / bounds.height) * 9,
  };
}

function installOutlineResize(outline) {
  const list = outline.querySelector(":scope > :is(nav, ol)");
  if (!list) return;

  const key = "night-notes-outline-height";
  let preferredHeight = Number(readSetting(key)) || 0;
  let drag;
  let resizeFrame = 0;
  let appliedHeight;
  let appliedMaximum;
  const compact = matchMedia("(max-width: 900px)");
  const grip = document.createElement("div");
  grip.className = "outline-resize";
  grip.tabIndex = 0;
  grip.setAttribute("role", "separator");
  grip.setAttribute("aria-orientation", "horizontal");
  grip.setAttribute("aria-label", "调整文章目录高度");
  grip.title = "拖动或按上下方向键调整目录高度";
  list.classList.add("resizable-outline-list");
  list.after(grip);

  const minimum = 80;
  const maximum = () => Math.max(minimum, Math.floor(compact.matches ? innerHeight * .62 : innerHeight - 130));
  const clamp = (height) => Math.min(maximum(), Math.max(minimum, Math.round(height)));
  const currentHeight = () => clamp(list.getBoundingClientRect().height);

  function updateHeight() {
    resizeFrame = 0;
    if (!outline.open || outline.hidden) return;
    const limit = maximum();
    const height = preferredHeight ? clamp(preferredHeight) : currentHeight();
    if (preferredHeight) {
      if (appliedHeight !== height) list.style.height = `${height}px`;
      if (appliedMaximum !== limit) list.style.maxHeight = `${limit}px`;
      appliedHeight = height;
      appliedMaximum = limit;
    }
    grip.setAttribute("aria-valuemin", String(minimum));
    grip.setAttribute("aria-valuemax", String(limit));
    grip.setAttribute("aria-valuenow", String(height));
    grip.setAttribute("aria-valuetext", `${height} 像素`);
  }

  function scheduleHeight() {
    if (!resizeFrame) resizeFrame = requestAnimationFrame(updateHeight);
  }

  grip.addEventListener("pointerdown", (event) => {
    if (!event.isPrimary || event.button !== 0 || drag) return;
    drag = { id: event.pointerId, top: event.clientY, height: currentHeight(), moved: false };
    grip.focus({ preventScroll: true });
    grip.setPointerCapture(event.pointerId);
    grip.dataset.dragging = "";
  });
  grip.addEventListener("pointermove", (event) => {
    if (drag?.id !== event.pointerId || event.clientY === drag.top && !drag.moved) return;
    drag.moved = true;
    preferredHeight = clamp(drag.height + event.clientY - drag.top);
    scheduleHeight();
  });
  grip.addEventListener("lostpointercapture", (event) => {
    if (drag?.id !== event.pointerId) return;
    if (drag.moved) {
      writeSetting(key, String(preferredHeight));
      scheduleHeight();
    }
    drag = undefined;
    delete grip.dataset.dragging;
  });
  grip.addEventListener("keydown", (event) => {
    const adjustments = { ArrowUp: -24, ArrowDown: 24 };
    const limits = { Home: minimum, End: maximum() };
    if (!Object.hasOwn(adjustments, event.key) && !Object.hasOwn(limits, event.key)) return;
    event.preventDefault();
    preferredHeight = limits[event.key] ?? clamp((preferredHeight ? clamp(preferredHeight) : currentHeight()) + adjustments[event.key]);
    scheduleHeight();
    writeSetting(key, String(preferredHeight));
  });
  outline.addEventListener("toggle", scheduleHeight);
  window.addEventListener("resize", scheduleHeight);
  scheduleHeight();
}

export function installNotebookEffects() {
  const root = document.documentElement;
  const readingPage = root.classList.contains("note-reading-page");
  const hero = document.querySelector(".hero");
  const heroImage = hero?.querySelector(".hero-image");
  const dock = document.getElementById("mascotDock");
  const mascotFrame = dock?.querySelector(".mascot-frame");
  const mascotImage = mascotFrame?.querySelector("img");
  const effectsToggle = document.getElementById("effectsToggle");
  const mascotToggle = document.getElementById("mascotToggle");
  const eyes = Array.from(dock?.querySelectorAll("[data-mascot-pupil]") || [], (pupil) => ({
    pupil,
    eye: pupil.closest("[data-mascot-eye]"),
  })).filter(({ eye }) => eye);
  if (mascotImage) {
    const showEyes = () => {
      const ready = () => { if (mascotImage.naturalWidth) dock.dataset.mascotReady = ""; };
      if (typeof mascotImage.decode === "function") mascotImage.decode().then(ready, ready);
      else ready();
    };
    if (mascotImage.complete && mascotImage.naturalWidth) showEyes();
    else mascotImage.addEventListener("load", showEyes, { once: true });
  }
  const finePointer = window.matchMedia("(any-hover: hover) and (any-pointer: fine)");
  const compactLayout = window.matchMedia("(max-width: 44rem)");
  const reducedMotion = window.matchMedia("(prefers-reduced-motion: reduce)");
  const chapterFade = document.querySelector(".chapter-fade");
  const chapterLanding = document.querySelector(".chapter-landing");
  const resizableOutline = document.querySelector("[data-reader-toc], [data-html-toc]");
  const compactOutline = matchMedia("(max-width: 900px)");
  if (resizableOutline) {
    installOutlineResize(resizableOutline);
    resizableOutline.closest(".note-toc, .html-note-toc").dataset.enhancedOutline = "";
  }
  const navigation = document.createElement("div");
  navigation.className = "reading-tools";
  const directoryButton = document.createElement("button");
  directoryButton.type = "button";
  directoryButton.className = "reading-directory";
  directoryButton.textContent = "目录";
  directoryButton.hidden = true;
  const topButton = document.createElement("button");
  topButton.type = "button";
  topButton.className = "back-to-top";
  topButton.setAttribute("aria-label", "返回顶部");
  topButton.innerHTML = '<span aria-hidden="true">↑</span><small aria-hidden="true"></small>';
  topButton.hidden = true;
  navigation.append(directoryButton, topButton);
  document.body.append(navigation);

  let embeddedProgress = 0;
  let scrollFrame = 0;
  let lastPercentage = -1;
  let maxScroll = 0;
  let measureScroll = true;
  let heroBounds;

  function updateNavigation() {
    scrollFrame = 0;
    if (landingAnimation && Math.abs(scrollY - landingScroll) > 2) clearChapterLanding();
    if (measureScroll) {
      maxScroll = root.scrollHeight - innerHeight;
      measureScroll = false;
    }
    const pageProgress = maxScroll > 0 ? scrollY / maxScroll : 0;
    const percent = Math.round(100 * Math.min(1, Math.max(pageProgress, embeddedProgress)));
    const hideDirectory = !resizableOutline || resizableOutline.hidden;
    const hideTop = scrollY < 280 && embeddedProgress === 0;
    if (directoryButton.hidden !== hideDirectory) directoryButton.hidden = hideDirectory;
    if (topButton.hidden !== hideTop) topButton.hidden = hideTop;
    if (lastPercentage !== percent) {
      lastPercentage = percent;
      topButton.lastElementChild.textContent = `${percent}%`;
      topButton.style.setProperty("--scroll-progress", `${percent}%`);
    }
  }

  function scheduleNavigation() {
    if (!scrollFrame) scrollFrame = requestAnimationFrame(updateNavigation);
  }

  function refreshNavigation() {
    measureScroll = true;
    heroBounds = undefined;
    scheduleNavigation();
  }

  function updateDirectoryState() {
    const open = resizableOutline.open && !resizableOutline.hidden;
    directoryButton.setAttribute("aria-expanded", String(open));
    const label = compactOutline.matches && open ? "收起目录" : "目录";
    if (directoryButton.textContent !== label) directoryButton.textContent = label;
  }

  function dismissCompactOutline() {
    if (!compactOutline.matches || !resizableOutline.open) return false;
    resizableOutline.open = false;
    return true;
  }

  if (resizableOutline) {
    directoryButton.setAttribute("aria-controls", resizableOutline.id);
    updateDirectoryState();
    resizableOutline.addEventListener("toggle", updateDirectoryState);
    compactOutline.addEventListener("change", updateDirectoryState);
    document.addEventListener("keydown", event => {
      if (event.key !== "Escape" || !dismissCompactOutline()) return;
      event.preventDefault();
      directoryButton.focus({ preventScroll: true });
    });
    document.addEventListener("pointerdown", event => {
      if (event.button !== 0 || !compactOutline.matches || !resizableOutline.open) return;
      if (!resizableOutline.contains(event.target) && !directoryButton.contains(event.target)) dismissCompactOutline();
    }, { passive: true });
    document.addEventListener("notebook-frame-click", dismissCompactOutline);
  }

  directoryButton.addEventListener("click", () => {
    if (!resizableOutline || resizableOutline.hidden) return;
    resizableOutline.open = compactOutline.matches ? !resizableOutline.open : true;
    if (!resizableOutline.open) return;
    resizableOutline.querySelector("summary")?.focus({ preventScroll: true });
    if (!compactOutline.matches) resizableOutline.scrollIntoView({ behavior: "instant", block: "nearest" });
  });

  function returnToTop() {
    const animated = enabled && !reducedMotion.matches;
    const longJump = readingPage && (scrollY >= innerHeight || embeddedProgress > 0);
    clearChapterLanding();
    if (longJump) fadeChapter();
    if (animated) topButton.firstElementChild.animate?.(
      [{ transform: "translateY(3px)" }, { transform: "translateY(-5px)" }, { transform: "translateY(0)" }],
      { duration: 440, easing: "ease-out" }
    );
    window.scrollTo({ top: 0, behavior: animated && (!readingPage || scrollY < innerHeight) ? "smooth" : "instant" });
    document.dispatchEvent(new Event("notebook-frame-top"));
  }

  topButton.addEventListener("click", returnToTop);
  document.querySelector('.site-footer a[href="#top"]')?.addEventListener("click", (event) => {
    event.preventDefault();
    returnToTop();
  });
  window.addEventListener("scroll", () => {
    heroBounds = undefined;
    scheduleNavigation();
  }, { passive: true });
  window.addEventListener("resize", refreshNavigation);
  window.addEventListener("pageshow", refreshNavigation);
  document.addEventListener("notebook-frame-progress", (event) => {
    embeddedProgress = event.detail;
    scheduleNavigation();
  });
  if (typeof ResizeObserver === "function") new ResizeObserver(refreshNavigation).observe(document.body);
  scheduleNavigation();

  let preference = readSetting(effectsKey);
  let mascotPreference = readSetting(mascotKey);
  let enabled;
  let pointer = null;
  let frame = 0;
  let eyeGeometry;
  let layer = null;
  let fadeAnimation;
  let landingAnimation;
  let landingScroll = 0;
  const bursts = [];

  function fadeChapter() {
    if (!enabled || reducedMotion.matches || !chapterFade?.animate) return;
    fadeAnimation?.cancel();
    fadeAnimation = chapterFade.animate([{ opacity: .58 }, { opacity: 0 }], { duration: 170, easing: "ease-out" });
  }

  function clearChapterLanding() {
    landingAnimation?.cancel();
    landingAnimation = undefined;
  }

  function showChapterLanding({ detail }) {
    if (!enabled || reducedMotion.matches || !chapterLanding?.animate || !detail) return;
    const { left, top, width, height, viewportWidth = innerWidth, viewportHeight = innerHeight } = detail;
    const maxWidth = Math.min(innerWidth, viewportWidth);
    const maxHeight = Math.min(innerHeight, viewportHeight);
    if (![left, top, width, height, maxWidth, maxHeight].every(Number.isFinite)
        || left < 0 || left >= maxWidth || width <= 0 || top >= maxHeight || height <= 0 || top + height <= 0) return;
    clearChapterLanding();
    const startX = Math.max(0, left - 11);
    const startY = Math.max(0, top - 4);
    chapterLanding.style.left = `${startX}px`;
    chapterLanding.style.top = `${startY}px`;
    chapterLanding.style.width = `${Math.min(left + width + 8, maxWidth) - startX}px`;
    chapterLanding.style.height = `${Math.min(top + height + 4, maxHeight) - startY}px`;
    landingScroll = scrollY;
    const animation = chapterLanding.animate([
      { opacity: .25, transform: "translateX(-7px) scaleY(.6)" },
      { offset: .16, opacity: 1, transform: "none" },
      { offset: .68, opacity: 1, transform: "none" },
      { opacity: 0, transform: "none" },
    ], { duration: 850, easing: "ease-out" });
    landingAnimation = animation;
    animation.onfinish = () => {
      if (landingAnimation === animation) landingAnimation = undefined;
    };
  }

  function releaseBurst(burst) {
    clearTimeout(burst.timer);
    burst.element.remove();
    const index = bursts.indexOf(burst);
    if (index >= 0) bursts.splice(index, 1);
  }

  function resetPointer() {
    pointer = null;
    if (frame) cancelAnimationFrame(frame);
    frame = 0;
    for (const { pupil } of eyes) setPosition(pupil, "--pupil", 0, 0);
    if (heroImage) setPosition(heroImage, "--hero", 0, 0);
  }

  function applyEffects() {
    enabled = preference === "on" || (preference !== "off" && !reducedMotion.matches);
    root.dataset.effects = enabled ? "on" : "off";
    effectsToggle?.setAttribute("aria-pressed", String(enabled));
    if (!enabled || reducedMotion.matches) {
      fadeAnimation?.cancel();
      clearChapterLanding();
    }
    if (!enabled) {
      resetPointer();
      for (const burst of [...bursts]) releaseBurst(burst);
    }
  }

  function applyMascot(visible) {
    if (!dock) return;
    dock.hidden = !visible;
    mascotToggle?.setAttribute("aria-pressed", String(visible));
    if (!visible) {
      for (const { pupil } of eyes) setPosition(pupil, "--pupil", 0, 0);
    }
  }

  function syncMascot() {
    applyMascot(mascotPreference === "show"
      || (mascotPreference !== "hide" && finePointer.matches && !compactLayout.matches));
  }

  function paintPointer() {
    frame = 0;
    if (!pointer) return;
    const mascotBox = mascotFrame && eyes.length && !dock.hidden && dock.hasAttribute("data-mascot-ready")
      ? mascotFrame.getBoundingClientRect() : null;
    if (mascotBox && (!eyeGeometry
        || Math.abs(eyeGeometry.width - mascotBox.width) > .1 || Math.abs(eyeGeometry.height - mascotBox.height) > .1)) {
      eyeGeometry = {
        width: mascotBox.width,
        height: mascotBox.height,
        eyes: eyes.map(({ eye, pupil }) => {
          const box = eye.getBoundingClientRect();
          return {
            left: box.left - mascotBox.left, top: box.top - mascotBox.top, width: box.width, height: box.height,
            pupilSize: pupil.getBoundingClientRect(),
          };
        }),
      };
    }
    const parallax = heroImage ? heroOffset(pointer, heroBounds ??= hero.getBoundingClientRect()) : null;
    // The eye masks translate together with the floating frame.
    if (mascotBox) {
      eyeGeometry.eyes.forEach(({ left, top, width, height, pupilSize }, index) => {
        const { x, y } = pupilOffset(pointer, { left: mascotBox.left + left, top: mascotBox.top + top, width, height }, pupilSize);
        setPosition(eyes[index].pupil, "--pupil", x, y);
      });
    }
    if (parallax) setPosition(heroImage, "--hero", parallax.x, parallax.y);
  }

  function trackPointer(event) {
    if (!enabled || !finePointer.matches || event.pointerType !== "mouse") return;
    if (!heroImage && (!mascotFrame || dock.hidden || !dock.hasAttribute("data-mascot-ready"))) return;
    pointer = { x: event.clientX, y: event.clientY };
    if (!frame) frame = requestAnimationFrame(paintPointer);
  }

  function makeSpark(index) {
    const spark = document.createElement("span");
    const angle = (index / 12 + Math.random() * 0.045) * Math.PI * 2;
    const radius = 28 + Math.random() * 36;
    const star = index % 3 === 0;

    spark.className = "click-spark";
    spark.dataset.shape = star ? "star" : "dot";
    setPosition(spark, "--spark", Math.cos(angle) * radius, Math.sin(angle) * radius);
    spark.style.setProperty("--spark-rotation", 55 + Math.random() * 120 + "deg");
    spark.style.setProperty("--spark-size", (star ? 11 : 5) + Math.random() * 4 + "px");
    spark.style.setProperty("--spark-color", sparkColors[index % sparkColors.length]);
    spark.style.setProperty("--spark-duration", 520 + Math.random() * 220 + "ms");
    spark.style.setProperty("--spark-delay", Math.random() * 45 + "ms");
    return spark;
  }

  function sparkAt(event) {
    if (!enabled || reducedMotion.matches || event.button !== 0 || event.pointerType !== "mouse") return;
    if (event.target?.closest?.(".reading-tools, [data-reader-toc], [data-html-toc]")) return;
    if (!layer) {
      layer = document.createElement("div");
      layer.className = "click-spark-layer";
      layer.setAttribute("aria-hidden", "true");
      document.body.append(layer);
    }

    if (bursts.length >= 5) releaseBurst(bursts[0]);
    const element = document.createElement("span");
    element.className = "click-spark-burst";
    setPosition(element, "--burst", event.clientX, event.clientY);
    const sparks = Array.from({ length: 12 }, (_, index) => makeSpark(index));
    element.append(...sparks);
    layer.append(element);
    const burst = { element, timer: setTimeout(() => releaseBurst(burst), 850) };
    bursts.push(burst);
  }

  effectsToggle?.addEventListener("click", () => {
    preference = enabled ? "off" : "on";
    writeSetting(effectsKey, preference);
    applyEffects();
  });

  mascotToggle?.addEventListener("click", () => {
    if (!dock) return;
    mascotPreference = dock.hidden ? "show" : "hide";
    writeSetting(mascotKey, mascotPreference);
    syncMascot();
  });

  applyEffects();
  syncMascot();

  reducedMotion.addEventListener("change", applyEffects);
  finePointer.addEventListener("change", () => {
    resetPointer();
    syncMascot();
  });
  compactLayout.addEventListener("change", syncMascot);
  if (heroImage || mascotFrame) window.addEventListener("pointermove", trackPointer, { passive: true });
  window.addEventListener("pointerdown", sparkAt, { passive: true });
  document.addEventListener("notebook-frame-click", (event) => sparkAt(event.detail));
  if (chapterLanding) {
    document.addEventListener("notebook-chapter-landed", showChapterLanding);
    document.addEventListener("notebook-chapter-clear", clearChapterLanding);
  }
  root.addEventListener("pointerleave", resetPointer);
  window.addEventListener("blur", resetPointer);
  document.addEventListener("visibilitychange", () => {
    if (document.hidden) resetPointer();
  });
}

if (typeof document !== "undefined") {
  if (document.readyState === "loading") {
    document.addEventListener("DOMContentLoaded", installNotebookEffects, { once: true });
  } else {
    installNotebookEffects();
  }
}
