const preferenceKey = "repo-index-theme-mode";
const modes = ["dark", "light", "auto"];

export function initializeTheme() {
  const select = document.getElementById("themeSelect");
  let savedMode;
  try { savedMode = localStorage.getItem(preferenceKey); } catch {}
  const initialMode = modes.includes(savedMode) ? savedMode : "dark";

  function apply(mode) {
    const hour = new Date().getHours();
    const theme = mode === "auto" ? (hour >= 7 && hour < 19 ? "light" : "dark") : mode;
    document.documentElement.dataset.theme = theme;
    document.dispatchEvent(new CustomEvent("notebook-theme-change", { detail: theme }));
  }

  if (select) {
    select.value = initialMode;
    select.addEventListener("change", () => {
      try { localStorage.setItem(preferenceKey, select.value); } catch {}
      apply(select.value);
    });
  }
  apply(initialMode);
}
