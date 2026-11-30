import { beginLogin, configured, finishLogin, logoutCookies, signedIn } from "./auth.mjs";
import { createRepository, GitHubError } from "./github.mjs";
import {
  BRANCH, FILE_LIMIT, REPOSITORY, REQUEST_LIMIT, SITE_URL, UPLOAD_COUNT_LIMIT, UPLOAD_LIMIT,
  categoriesIn, isEditablePath, isManagedPath, isPath, isUploadPath, listFiles,
} from "./notebook-paths.mjs";

const encoder = new TextEncoder();
const decoder = new TextDecoder("utf-8", { fatal: true });
const SHA = /^[a-f0-9]{40}$/u;
const jsonLimit = FILE_LIMIT * 2 + 16_384;
const security = {
  "Content-Security-Policy": "default-src 'none'; script-src 'self'; style-src 'self'; img-src 'self' data: blob: https:; font-src 'self'; connect-src 'self'; base-uri 'none'; form-action 'self'; frame-ancestors 'none'; object-src 'none'",
  "Referrer-Policy": "no-referrer",
  "X-Content-Type-Options": "nosniff",
  "X-Frame-Options": "DENY",
  "Permissions-Policy": "camera=(), microphone=(), geolocation=()",
};

class RequestError extends Error {
  constructor(status, message) {
    super(message);
    this.status = status;
  }
}

function json(value, status = 200, cookies = []) {
  const headers = new Headers({ "Cache-Control": "no-store" });
  for (const cookie of cookies) headers.append("Set-Cookie", cookie);
  return Response.json(value, { status, headers });
}

function secure(response) {
  const headers = new Headers(response.headers);
  for (const [key, value] of Object.entries(security)) headers.set(key, value);
  return new Response(response.body, { status: response.status, statusText: response.statusText, headers });
}

function error(status, message) {
  throw new RequestError(status, message);
}

function assertOrigin(request, env) {
  if (request.headers.get("Origin") !== env.ADMIN_ORIGIN) error(403, "只能从管理页面提交此操作。");
}

function declaredLength(request, maxBytes) {
  const value = request.headers.get("Content-Length");
  if (value === null) return null;
  const length = Number(value);
  if (length > maxBytes) error(413, "本次提交的文件过大。");
  return Number.isSafeInteger(length) && length >= 0 ? length : null;
}

async function readBody(request, maxBytes) {
  if (declaredLength(request, maxBytes) !== null) {
    const buffer = await request.arrayBuffer();
    if (buffer.byteLength > maxBytes) error(413, "本次提交的文件过大。");
    return new Uint8Array(buffer);
  }
  const body = request.body;
  if (!body) error(400, "缺少提交内容。");

  const reader = body.getReader();
  const parts = [];
  let size = 0;
  try {
    while (true) {
      const { done, value } = await reader.read();
      if (done) break;
      size += value.byteLength;
      if (size > maxBytes) {
        await reader.cancel();
        error(413, "本次提交的文件过大。");
      }
      parts.push(value);
    }
  } finally {
    reader.releaseLock();
  }

  const bytes = new Uint8Array(size);
  let offset = 0;
  for (const part of parts) {
    bytes.set(part, offset);
    offset += part.byteLength;
  }
  return bytes;
}

async function readJson(request, limit) {
  if (!/^application\/json(?:\s*;|$)/iu.test(request.headers.get("Content-Type") ?? "")) {
    error(415, "无法读取提交格式。");
  }
  const content = await readBody(request, limit);
  try {
    const data = JSON.parse(decoder.decode(content));
    if (data && typeof data === "object" && !Array.isArray(data)) return data;
  } catch {}
  return error(400, "提交内容格式不正确。");
}

async function readMultipart(request) {
  const type = request.headers.get("Content-Type") ?? "";
  if (!/^multipart\/form-data\s*;/iu.test(type)) error(415, "请使用管理页面上传文件。");
  const length = declaredLength(request, REQUEST_LIMIT);
  const input = length === null
    ? new Response(await readBody(request, REQUEST_LIMIT), { headers: { "Content-Type": type } })
    : request;
  try {
    return await input.formData();
  } catch {
    return error(400, "无法读取上传文件。");
  }
}

function managedEntry(snapshot, path) {
  if (!isManagedPath(path)) error(400, "这个路径不在笔记管理范围内。");
  const entry = snapshot.entries.find(item => item.path === path && item.type === "blob" && item.mode.startsWith("100"));
  if (!entry) error(404, "找不到这篇笔记或附件。");
  return entry;
}

function currentFile(snapshot, path, sha) {
  if (typeof sha !== "string" || !SHA.test(sha)) error(400, "缺少有效的文件版本。");
  const entry = managedEntry(snapshot, path);
  if (entry.sha !== sha) error(409, "文件已在 GitHub 上更新，请重新打开后再操作。");
  return entry;
}

function checkedNewPaths(snapshot, changes) {
  const existing = new Map(snapshot.entries.map(entry => [entry.path.toLowerCase(), entry]));
  for (const change of changes) {
    const segments = change.path.split("/");
    const file = segments.pop();
    let path = "";
    for (const segment of segments) {
      path += (path ? "/" : "") + segment;
      const key = path.toLowerCase();
      const entry = existing.get(key);
      if (entry && (entry.type !== "tree" || entry.path !== path)) error(409, "分类或附件目录与已有路径冲突。");
      existing.set(key, { path, type: "tree" });
    }
    path += "/" + file;
    const key = path.toLowerCase();
    if (existing.has(key)) error(409, "存在同名文件，请在编辑页修改现有笔记，或更换上传文件名。");
    existing.set(key, { path, type: "blob" });
  }
}

async function upload(request, repository) {
  const data = await readMultipart(request);
  const category = data.get("category");
  if (!isPath(category)) error(400, "请填写有效的分类名称，子分类用 / 分隔。");

  const files = data.getAll("files");
  if (!files.length || files.length > UPLOAD_COUNT_LIMIT) error(400, "每次可上传 1 到 20 个文件。");
  if (files.some(file => !file || typeof file.arrayBuffer !== "function")) error(400, "上传列表包含无效文件。");
  if (files.some(file => file.size > FILE_LIMIT) || files.reduce((total, file) => total + file.size, 0) > UPLOAD_LIMIT) {
    error(413, "每个文件最多 8 MiB，每次上传合计最多 24 MiB。");
  }

  let paths = files.map(file => file.name);
  const rawPaths = data.get("paths");
  if (rawPaths !== null) {
    try {
      paths = typeof rawPaths === "string" ? JSON.parse(rawPaths) : null;
    } catch {
      error(400, "上传路径格式不正确。");
    }
  }
  if (!Array.isArray(paths) || paths.length !== files.length || paths.some(path => !isUploadPath(path))) {
    error(400, "文件名或附件格式不受支持。");
  }

  const changes = files.map((file, index) => ({
    path: "notes/" + category + "/" + paths[index],
    async bytes() {
      return new Uint8Array(await file.arrayBuffer());
    },
  }));
  if (changes.some(change => !isPath(change.path))) error(400, "上传路径太长或包含不支持的字符。");

  const snapshot = await repository.snapshot();
  checkedNewPaths(snapshot, changes);
  const commit = await repository.commit(snapshot, changes, "上传笔记文件：" + category);
  return json({ ok: true, commit }, 201);
}

async function note(request, repository, url) {
  if (request.method === "GET") {
    const path = url.searchParams.get("path");
    if (!isManagedPath(path) || !isEditablePath(path)) error(400, "目前只能打开 Markdown 笔记的编辑器。");
    const entry = managedEntry(await repository.snapshot(), path);
    if (entry.size > FILE_LIMIT) error(413, "这篇笔记超过 8 MiB，无法在网页内编辑。");
    return json({ path, sha: entry.sha, content: await repository.markdown(entry.sha) });
  }

  const editing = request.method === "PUT";
  const data = await readJson(request, editing ? jsonLimit : 16_384);
  const { path, sha, content } = data;
  if (!isManagedPath(path) || (editing && !isEditablePath(path))) error(400, "这个路径不在该操作的笔记范围内。");
  const bytes = editing && typeof content === "string" ? encoder.encode(content) : null;
  if (editing && !bytes) error(400, "缺少 Markdown 正文。");
  if (bytes && bytes.length > FILE_LIMIT) error(413, "Markdown 正文最多 8 MiB。");

  const snapshot = await repository.snapshot();
  const entry = currentFile(snapshot, path, sha);
  if (editing && content === await repository.markdown(entry.sha)) {
    return json({ ok: true, commit: snapshot.head, changed: false });
  }

  const change = { path, mode: entry.mode };
  if (editing) change.bytes = () => bytes;
  const commit = await repository.commit(snapshot, [change], (editing ? "编辑笔记：" : "删除笔记文件：") + path);
  return json({ ok: true, commit });
}

function githubError(cause) {
  if (cause.stage === "ref" && [409, 422].includes(cause.status)) {
    return json({ error: "仓库在提交期间有更新，请重新载入后重试。" }, 409);
  }
  if (cause.stage === "tree" && cause.status === 413) {
    return json({ error: "仓库文件清单过大，这次操作已停止。" }, 502);
  }
  if (cause.stage === "read" && cause.status === 422) {
    return json({ error: "无法将这个文件读取为 UTF-8 Markdown。" }, 422);
  }
  if (cause.stage === "installation" || cause.status === 401 || cause.status === 403) {
    return json({ error: "GitHub 拒绝了请求，请检查仓库安装权限，或稍后重试。" }, 502);
  }
  return json({ error: "GitHub 暂时无法完成请求，请稍后重试。" }, 502);
}

const routes = new Map([
  ["/api/session", ["GET"]],
  ["/auth/login", ["GET"]],
  ["/auth/callback", ["GET"]],
  ["/auth/logout", ["POST"]],
  ["/api/notes", ["GET"]],
  ["/api/note", ["GET", "PUT", "DELETE"]],
  ["/api/upload", ["POST"]],
]);

async function respond(request, env) {
  const url = new URL(request.url);
  const path = url.pathname;
  const method = request.method;
  if (!path.startsWith("/api/") && !path.startsWith("/auth/")) {
    return env.ASSETS.fetch(request);
  }

  const methods = routes.get(path);
  if (!methods) error(404, "没有这个操作。");
  if (!methods.includes(method)) error(405, "请求方法不受支持。");

  const ready = configured(env, url.origin);
  if (path === "/api/session") {
    return json({
      configured: ready, signedIn: ready && await signedIn(request, env),
      repository: REPOSITORY, branch: BRANCH, siteUrl: SITE_URL,
    });
  }
  if (!ready) error(503, "管理服务还未配置 GitHub 登录。");
  if (path === "/auth/login") return beginLogin(env);
  if (path === "/auth/callback") return finishLogin(request, env, url);
  if (method !== "GET") assertOrigin(request, env);
  if (path === "/auth/logout") return json({ ok: true }, 200, logoutCookies());
  if (!await signedIn(request, env)) error(401, "请先使用仓库所有者的 GitHub 账号登录。");

  const repository = createRepository(env);
  if (path === "/api/notes") {
    const snapshot = await repository.snapshot();
    return json({ files: listFiles(snapshot.entries), categories: categoriesIn(snapshot.entries) });
  }
  return path === "/api/upload" ? upload(request, repository) : note(request, repository, url);
}

export default {
  async fetch(request, env) {
    try {
      return secure(await respond(request, env));
    } catch (cause) {
      if (cause instanceof RequestError) return secure(json({ error: cause.message }, cause.status));
      if (cause instanceof GitHubError) return secure(githubError(cause));
      return secure(json({ error: "管理服务暂时不可用，请稍后重试。" }, 502));
    }
  },
};
