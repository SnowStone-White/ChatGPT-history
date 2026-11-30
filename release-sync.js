const RELEASE_CACHE_KEY = `chatgpt-history:published-index:v1:${new URL("./", import.meta.url).pathname}`;
const BUILD_ID_PATTERN = /^[0-9a-f]{64}$/;
const LOCATION_PATTERN = /^[^\\\x00-\x1f\x7f]+$/;

export const VERSION_CHECK_INTERVAL = 5 * 60 * 1000;

export function isSitePath(path) {
  return typeof path === "string" && LOCATION_PATTERN.test(path)
    && path.split("/").every((part) => part && part !== "." && part !== "..");
}

function readRelease(value) {
  if (!value || value.schemaVersion !== 1 || typeof value.buildId !== "string"
      || !BUILD_ID_PATTERN.test(value.buildId) || value.manifestPath !== `manifest.${value.buildId}.json`
      || typeof value.sourceCommit !== "string" || !/^[0-9a-f]{40,64}$/.test(value.sourceCommit)
      || typeof value.generatedAt !== "string" || !Number.isFinite(Date.parse(value.generatedAt))
      || !Number.isSafeInteger(value.releaseOrder) || value.releaseOrder < 0
      || !Number.isSafeInteger(value.filesCount) || value.filesCount < 0) {
    throw new Error("版本文件格式不正确");
  }
  return value;
}

function readManifest(value, release) {
  if (!value || value.schemaVersion !== 1 || value.buildId !== release.buildId
      || value.latestCommit !== release.sourceCommit || value.generatedAt !== release.generatedAt
      || value.releaseOrder !== release.releaseOrder
      || !Array.isArray(value.files) || value.files.length !== release.filesCount
      || value.files.some((file) => !file || !isSitePath(file.path) || !isSitePath(file.viewPath)
        || !isSitePath(file.browsePath) || typeof file.name !== "string" || typeof file.type !== "string"
        || !Number.isSafeInteger(file.size) || file.size < 0)) {
    throw new Error("文件清单与当前版本不匹配");
  }
  return value;
}

function readCache() {
  try {
    const cached = JSON.parse(localStorage.getItem(RELEASE_CACHE_KEY));
    const release = readRelease(cached?.release);
    return { release, manifest: readManifest(cached.manifest, release) };
  } catch {
    return null;
  }
}

function writeCache(release, manifest) {
  try {
    localStorage.setItem(RELEASE_CACHE_KEY, JSON.stringify({ release, manifest }));
  } catch {
    // Browsing still works in this tab when storage is unavailable.
  }
}

function isNewRelease(release, previous) {
  return !previous || (release.buildId !== previous.buildId
    && (release.releaseOrder > previous.releaseOrder
      || (release.releaseOrder === previous.releaseOrder && Date.parse(release.generatedAt) >= Date.parse(previous.generatedAt))));
}

function retryAfterMilliseconds(response) {
  const value = response.headers.get("Retry-After");
  if (!value) return 60_000;
  const seconds = Number(value);
  if (Number.isFinite(seconds)) return Math.max(1_000, seconds * 1_000);
  const date = Date.parse(value);
  return Number.isFinite(date) ? Math.max(1_000, date - Date.now()) : 60_000;
}

export function createReleaseSync({ onManifest, onStatus }) {
  let currentRelease = null;
  let queuedRelease = null;
  let loadingManifest = null;
  let manifestRequest = null;
  let versionRequest = null;
  let lastCheck = 0;
  let blockedUntil = 0;

  async function getJson(path, cache) {
    const response = await fetch(`./${path}`, { cache, signal: AbortSignal.timeout(12_000) });
    if (response.status === 429 || (response.status === 503 && response.headers.has("Retry-After"))) {
      blockedUntil = Date.now() + retryAfterMilliseconds(response);
    }
    if (!response.ok) throw new Error(`${path} 读取失败（HTTP ${response.status}）`);
    if (response.url && new URL(response.url).origin !== location.origin) throw new Error("索引地址无效");
    return response.json();
  }

  async function applyQueuedReleases() {
    while (queuedRelease) {
      loadingManifest = queuedRelease;
      queuedRelease = null;
      for (const delay of [0, 1_000, 3_000]) {
        if (delay) await new Promise((resolve) => setTimeout(resolve, delay));
        if (queuedRelease) break;
        try {
          const manifest = readManifest(await getJson(loadingManifest.manifestPath, delay ? "reload" : "default"), loadingManifest);
          if (!queuedRelease) {
            currentRelease = loadingManifest;
            writeCache(currentRelease, manifest);
            onManifest(manifest, currentRelease, "已同步");
          }
          break;
        } catch {
          if (delay === 3_000 || Date.now() < blockedUntil) {
            onStatus("读取清单失败，稍后重试", Boolean(currentRelease));
            break;
          }
        }
      }
      loadingManifest = null;
    }
  }

  function receiveRelease(raw) {
    let release;
    try {
      release = readRelease(raw);
    } catch {
      return Promise.resolve(false);
    }
    const latest = queuedRelease || loadingManifest || currentRelease;
    if (!isNewRelease(release, latest) || Date.now() < blockedUntil) {
      return manifestRequest || Promise.resolve(false);
    }
    queuedRelease = release;
    manifestRequest ??= applyQueuedReleases().finally(() => { manifestRequest = null; });
    return manifestRequest;
  }

  function check({ force = false } = {}) {
    if (versionRequest) return versionRequest;
    const now = Date.now();
    if (now < blockedUntil || (!force && now - lastCheck < 10_000)) return Promise.resolve();
    lastCheck = now;

    versionRequest = (async () => {
      try {
        const release = readRelease(await getJson("version.json", "no-cache"));
        if (currentRelease?.buildId === release.buildId) {
          onStatus("已核对最新版本", true);
        } else {
          await receiveRelease(release);
        }
      } catch {
        onStatus("版本检查暂不可用，稍后重试", Boolean(currentRelease));
      }
    })().finally(() => { versionRequest = null; });
    return versionRequest;
  }

  function start() {
    const cached = readCache();
    if (cached) {
      currentRelease = cached.release;
      onManifest(cached.manifest, cached.release, "本地缓存");
    }
    return check();
  }

  return { start, check, receiveRelease };
}
