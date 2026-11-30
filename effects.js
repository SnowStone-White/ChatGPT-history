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

export function installNotebookEffects() {
  const root = document.documentElement;
  const hero = document.querySelector(".hero");
  const dock = document.getElementById("mascotDock");
  const effectsToggle = document.getElementById("effectsToggle");
  const mascotToggle = document.getElementById("mascotToggle");
  const eyes = Array.from(dock?.querySelectorAll("[data-mascot-pupil]") || [], (pupil) => ({
    pupil,
    eye: pupil.closest("[data-mascot-eye]"),
  })).filter(({ eye }) => eye);
  const finePointer = window.matchMedia("(any-hover: hover) and (any-pointer: fine)");
  const compactLayout = window.matchMedia("(max-width: 44rem)");
  const reducedMotion = window.matchMedia("(prefers-reduced-motion: reduce)");

  let preference = readSetting(effectsKey);
  let mascotPreference = readSetting(mascotKey);
  let enabled;
  let pointer = null;
  let frame = 0;
  let layer = null;
  const bursts = [];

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
    if (hero) setPosition(hero, "--hero", 0, 0);
  }

  function applyEffects() {
    enabled = preference === "on" || (preference !== "off" && !reducedMotion.matches);
    root.dataset.effects = enabled ? "on" : "off";
    effectsToggle?.setAttribute("aria-pressed", String(enabled));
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
    const offsets = dock && !dock.hidden ? eyes.map(({ eye, pupil }) =>
      pupilOffset(pointer, eye.getBoundingClientRect(), pupil.getBoundingClientRect())
    ) : null;
    const parallax = hero ? heroOffset(pointer, hero.getBoundingClientRect()) : null;

    offsets?.forEach(({ x, y }, index) => setPosition(eyes[index].pupil, "--pupil", x, y));
    if (parallax) setPosition(hero, "--hero", parallax.x, parallax.y);
  }

  function trackPointer(event) {
    if (!enabled || !finePointer.matches || event.pointerType !== "mouse") return;
    pointer = { x: event.clientX, y: event.clientY };
    if (!frame) frame = requestAnimationFrame(paintPointer);
  }

  function makeSpark(index) {
    const spark = document.createElement("span");
    const angle = (index / 8 + Math.random() * 0.06) * Math.PI * 2;
    const radius = 15 + Math.random() * 26;
    const star = index % 3 === 0;

    spark.className = "click-spark";
    spark.dataset.shape = star ? "star" : "dot";
    setPosition(spark, "--spark", Math.cos(angle) * radius, Math.sin(angle) * radius);
    spark.style.setProperty("--spark-rotation", 55 + Math.random() * 120 + "deg");
    spark.style.setProperty("--spark-size", (star ? 7 : 3) + Math.random() * 3 + "px");
    spark.style.setProperty("--spark-color", sparkColors[index % sparkColors.length]);
    spark.style.setProperty("--spark-duration", 365 + Math.random() * 260 + "ms");
    spark.style.setProperty("--spark-delay", Math.random() * 45 + "ms");
    return spark;
  }

  function sparkAt(event) {
    if (!enabled || !finePointer.matches || event.button !== 0 || event.pointerType !== "mouse") return;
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
    const sparks = Array.from({ length: 8 }, (_, index) => makeSpark(index));
    element.append(...sparks);
    layer.append(element);
    const burst = { element, timer: setTimeout(() => releaseBurst(burst), 720) };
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
  window.addEventListener("pointermove", trackPointer, { passive: true });
  window.addEventListener("pointerdown", sparkAt, { passive: true });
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
