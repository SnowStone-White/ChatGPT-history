import { renderPreview } from "./admin-preview.js";

const byId = (id) => document.getElementById(id);

const owner = "SnowStone-White";
const repository = "ChatGPT-history";
const repoUrl = "https://github.com/" + owner + "/" + repository;
const namespace = "http://www.w3.org/2000/svg";
const maxFiles = 20;
const maxFileBytes = 8 * 1024 * 1024;
const maxTotalBytes = 24 * 1024 * 1024;
const uploadExtensions = new Set(["md", "markdown", "html", "htm", "png", "jpg", "jpeg", "webp", "gif", "avif", "pdf", "txt", "csv", "json", "zip"]);

const state = {
  files: [],
  categories: [],
  activeCategory: "",
  loading: false,
  listRequest: 0,
  listError: "",
  uploadFiles: [],
  editing: null,
  editRequest: 0,
  deleting: null,
};

const pendingDialogs = new Set();

function make(tag, className, text) {
  const element = document.createElement(tag);
  if (className) element.className = className;
  if (text !== undefined) element.textContent = text;
  return element;
}

function icon(name, small = false) {
  const symbol = document.createElementNS(namespace, "svg");
  symbol.setAttribute("class", small ? "icon small" : "icon");
  symbol.setAttribute("aria-hidden", "true");
  const use = document.createElementNS(namespace, "use");
  use.setAttribute("href", "#i-" + name);
  symbol.append(use);
  return symbol;
}

function action(label, iconName, className, callback) {
  const button = make("button", "button button-quiet " + className);
  button.type = "button";
  button.append(icon(iconName, true), make("span", "", label));
  button.addEventListener("click", callback);
  return button;
}

function prettySize(bytes) {
  if (bytes < 1024) return bytes + " B";
  if (bytes < 1024 * 1024) return (bytes / 1024).toFixed(1) + " KiB";
  return (bytes / (1024 * 1024)).toFixed(1) + " MiB";
}

function filename(path) {
  const pieces = path.split("/");
  return pieces[pieces.length - 1];
}

function displayError(id, message = "") {
  const element = byId(id);
  element.textContent = message;
  element.hidden = !message;
}

function notice(message, commit, isError = false) {
  const region = byId("notice");
  const link = byId("notice-link");
  byId("notice-text").textContent = message;
  region.toggleAttribute("data-error", isError);
  region.hidden = !message;
  link.hidden = !/^[a-f0-9]{40}$/i.test(commit ?? "");
  if (!link.hidden) link.href = repoUrl + "/commit/" + commit;
}

async function api(path, method = "GET", data) {
  const headers = { Accept: "application/json" };
  let body = data;
  if (data && !(data instanceof FormData)) {
    headers["Content-Type"] = "application/json";
    body = JSON.stringify(data);
  }
  let response;
  try {
    response = await fetch(path, { method, body, headers, credentials: "same-origin", cache: "no-store" });
  } catch {
    throw new Error("连接暂时不可用，请稍后重试。");
  }
  const value = await response.json().catch(() => null);
  if (!response.ok || !value) {
    const message = value && typeof value.error === "string"
      ? value.error
      : response.status === 401 ? "请重新登录 GitHub 后再试。" : "服务暂时不可用，请稍后重试。";
    const error = new Error(message);
    error.status = response.status;
    throw error;
  }
  return value;
}

function gate(message, { login = false, retry = false } = {}) {
  byId("session-gate").hidden = false;
  byId("workspace").hidden = true;
  byId("logout-button").hidden = true;
  byId("gate-message").textContent = message;
  byId("login-link").hidden = !login;
  byId("retry-login").hidden = !retry;
}

async function checkSession() {
  if (document.documentElement.hasAttribute("data-static-admin")) {
    gate("管理服务待部署。部署并关联 GitHub App 后，就可以登录上传、编辑和删除。");
    byId("admin-setup").hidden = false;
    return;
  }
  gate("正在检查登录状态…");
  const address = new URL(window.location.href);
  const auth = address.searchParams.get("auth");
  if (auth) {
    address.searchParams.delete("auth");
    window.history.replaceState(null, "", address);
  }
  try {
    const session = await api("/api/session");
    if (!session.configured) {
      gate("管理服务正在配置，请配置完成后再登录。");
      return;
    }
    if (!session.signedIn) {
      const message = auth === "denied"
        ? "此 GitHub 账号没有管理权限。"
        : auth === "failed" ? "登录没有完成，请重试。" : "使用仓库所有者的 GitHub 账号登录，开始管理笔记。";
      gate(message, { login: true });
      return;
    }
    byId("session-gate").hidden = true;
    byId("workspace").hidden = false;
    byId("logout-button").hidden = false;
    await loadFiles();
  } catch (error) {
    gate(error.message, { retry: true });
  }
}

function categoryOptions(files, categories) {
  const roots = new Map();
  roots.set("", { title: "全部文件", prefix: "" });
  for (const category of categories) {
    if (typeof category !== "string" || !category) continue;
    roots.set("notes/" + category, { title: category, prefix: "notes/" + category + "/", uploadCategory: category });
  }
  for (const file of files) {
    const pieces = file.path.split("/");
    const parent = pieces.slice(0, -1).join("/");
    if (pieces[0] === "notes" && pieces.length > 2) {
      const name = parent.slice("notes/".length);
      roots.set(parent, { title: name, prefix: parent + "/", uploadCategory: name });
    } else if (pieces.length === 1 || (pieces[0] === "notes" && pieces.length === 2)) {
      roots.set("~uncategorized", { title: "未分类" });
    } else {
      roots.set(parent, { title: parent, prefix: parent + "/" });
    }
  }
  return roots;
}

function inCategory(path, option) {
  if (option.prefix !== undefined) return path.startsWith(option.prefix);
  const pieces = path.split("/");
  return pieces.length === 1 || (pieces.length === 2 && pieces[0] === "notes");
}

function renderCategories() {
  const roots = categoryOptions(state.files, state.categories);
  if (!roots.has(state.activeCategory)) state.activeCategory = "";
  const nav = byId("category-list");
  const selected = document.activeElement?.getAttribute("data-category");
  const nodes = [];
  for (const [key, option] of roots) {
    const button = make("button", "category-button");
    button.type = "button";
    button.dataset.category = key;
    if (state.activeCategory === key) button.setAttribute("aria-current", "true");
    button.append(make("span", "", option.title), make("span", "", state.files.filter((file) => inCategory(file.path, option)).length));
    button.addEventListener("click", () => {
      state.activeCategory = key;
      renderFiles();
    });
    nodes.push(button);
  }
  nav.replaceChildren(...nodes);
  if (selected !== null && selected !== undefined) {
    nodes.find((button) => button.dataset.category === selected)?.focus();
  }
  return roots.get(state.activeCategory);
}

function fileRow(file) {
  const row = make("li", "file-row");
  row.dataset.type = file.type;
  const info = make("div", "file-info");
  const mark = make("span", "file-mark");
  mark.append(icon("file"));
  const copy = make("div", "file-copy");
  copy.append(make("span", "file-name", filename(file.path)), make("span", "file-path", file.path));
  info.append(mark, copy);
  const actions = make("div", "row-actions");
  if (file.editable) {
    const edit = action("编辑", "edit", "", () => openEditor(file.path));
    edit.setAttribute("aria-label", "编辑 " + filename(file.path));
    actions.append(edit);
  }
  const remove = action("删除", "trash", "delete-action", () => openDelete(file));
  remove.setAttribute("aria-label", "删除 " + filename(file.path));
  actions.append(remove);
  row.append(info, make("span", "file-size", prettySize(file.size)), actions);
  return row;
}

function renderFiles() {
  const option = renderCategories();
  const query = byId("file-search").value.trim().toLocaleLowerCase("zh-CN");
  const files = state.files.filter((file) => (
    inCategory(file.path, option) && file.path.toLocaleLowerCase("zh-CN").includes(query)
  ));
  byId("files-title").textContent = option.title;
  byId("file-count").textContent = state.loading && !state.files.length ? "" : files.length + " 个文件";
  byId("file-list").replaceChildren(...files.map(fileRow));
  const message = byId("files-message");
  message.textContent = state.loading && !state.files.length ? "正在读取文件…"
    : state.listError || (query ? "没有符合搜索的文件。" : "这个分类还没有文件。");
  message.hidden = !!files.length && !state.listError;
  byId("files-retry").hidden = !state.listError;
  byId("refresh-files").disabled = state.loading;
}

async function loadFiles({ refresh = false } = {}) {
  if (state.loading && !refresh) return;
  const request = ++state.listRequest;
  state.loading = true;
  state.listError = "";
  renderFiles();
  try {
    const data = await api("/api/notes");
    if (request !== state.listRequest) return;
    state.files = data.files.slice().sort((left, right) => left.path.localeCompare(right.path, "zh-CN"));
    state.categories = data.categories;
    const options = state.categories.map((category) => {
      const option = make("option");
      option.value = category;
      return option;
    });
    byId("upload-categories").replaceChildren(...options);
  } catch (error) {
    if (request === state.listRequest) state.listError = error.message;
  } finally {
    if (request === state.listRequest) {
      state.loading = false;
      renderFiles();
    }
  }
}

function setDialogBusy(dialog, label, submit) {
  pendingDialogs.add(dialog);
  dialog.setAttribute("aria-busy", "true");
  const controls = Array.from(dialog.querySelectorAll("button, input, textarea")).filter((control) => !control.disabled);
  const original = submit.querySelector("span").textContent;
  for (const control of controls) control.disabled = true;
  submit.querySelector("span").textContent = label;
  return () => {
    for (const control of controls) control.disabled = false;
    submit.querySelector("span").textContent = original;
    dialog.removeAttribute("aria-busy");
    pendingDialogs.delete(dialog);
  };
}

function closeDialog(dialog) {
  if (!pendingDialogs.has(dialog)) dialog.close();
}

async function finishMutation(dialog, message, commit, focusCategory) {
  const previousCategory = state.activeCategory;
  dialog.close();
  notice(message, commit);
  byId("notice").focus();
  await loadFiles({ refresh: true });
  if (focusCategory && state.activeCategory === previousCategory) {
    state.activeCategory = focusCategory;
    renderFiles();
  }
}

function pathError(path) {
  if (!path || path.split("/").some((segment) => !segment || segment.startsWith(".") || segment !== segment.trim() || /[\\\u0000-\u001f\u007f]/.test(segment))) {
    return "路径不能包含空目录、隐藏目录或无效字符。";
  }
  return "";
}

function uploadSize(files) {
  return files.reduce((total, entry) => total + entry.file.size, 0);
}

function renderUploadFiles() {
  const rows = state.uploadFiles.map((entry, index) => {
    const row = make("li", "upload-row");
    const remove = make("button", "button icon-button");
    remove.type = "button";
    remove.setAttribute("aria-label", "移除 " + entry.path);
    remove.append(icon("close", true));
    remove.addEventListener("click", () => {
      state.uploadFiles.splice(index, 1);
      displayError("upload-error");
      renderUploadFiles();
      byId("pick-files").focus();
    });
    row.append(make("span", "", entry.path), make("small", "", prettySize(entry.file.size)), remove);
    return row;
  });
  byId("upload-list").replaceChildren(...rows);
  byId("upload-summary").textContent = state.uploadFiles.length
    ? state.uploadFiles.length + " 个文件 · " + prettySize(uploadSize(state.uploadFiles))
    : "最多 " + maxFiles + " 个文件 · 合计 24 MiB";
  byId("submit-upload").disabled = state.uploadFiles.length === 0;
}

function addFiles(files, folder = false) {
  if (!files.length || pendingDialogs.has(byId("upload-dialog"))) return;
  let suggestedCategory = "";
  const pending = [...state.uploadFiles];
  for (const file of files) {
    let path = file.name;
    if (folder && file.webkitRelativePath.includes("/")) {
      const [root, ...relative] = file.webkitRelativePath.split("/");
      suggestedCategory ||= root;
      path = relative.join("/");
    }
    const ext = filename(path).split(".").pop().toLocaleLowerCase("en-US");
    if (pathError(path) || !filename(path).includes(".") || !uploadExtensions.has(ext)) {
      displayError("upload-error", "暂时不能上传 " + path + "。请选择支持的文件类型。");
      return;
    }
    if (file.size > maxFileBytes) {
      displayError("upload-error", path + " 超过单个文件 8 MiB 的限制。");
      return;
    }
    if (pending.some((entry) => entry.path === path)) {
      displayError("upload-error", "待上传列表已经包含 " + path + "。");
      return;
    }
    pending.push({ file, path });
  }
  if (pending.length > maxFiles || uploadSize(pending) > maxTotalBytes) {
    displayError("upload-error", "单次最多上传 20 个文件，总大小不超过 24 MiB。");
    return;
  }
  const category = byId("upload-category");
  if (!category.value && suggestedCategory) category.value = suggestedCategory;
  displayError("upload-error");
  state.uploadFiles = pending;
  renderUploadFiles();
}

function openUpload() {
  const active = categoryOptions(state.files, state.categories).get(state.activeCategory);
  byId("upload-category").value = active?.uploadCategory ?? "";
  state.uploadFiles = [];
  displayError("upload-error");
  renderUploadFiles();
  byId("upload-dialog").showModal();
  byId("upload-category").focus();
}

async function upload(event) {
  event.preventDefault();
  const category = byId("upload-category").value.trim();
  const problem = pathError(category);
  if (problem) {
    displayError("upload-error", problem);
    return;
  }
  if (!state.uploadFiles.length) return;
  const dialog = byId("upload-dialog");
  const request = new FormData();
  request.append("category", category);
  request.append("paths", JSON.stringify(state.uploadFiles.map((entry) => entry.path)));
  for (const entry of state.uploadFiles) request.append("files", entry.file);
  const release = setDialogBusy(dialog, "正在提交…", byId("submit-upload"));
  try {
    const result = await api("/api/upload", "POST", request);
    byId("file-search").value = "";
    void finishMutation(dialog, "上传已提交，部署完成后将在笔记网站显示。", result.commit, "notes/" + category);
  } catch (error) {
    displayError("upload-error", error.message);
  } finally {
    release();
  }
}

function selectEditorTab(showPreview) {
  for (const [id, selected] of [["edit-source-tab", !showPreview], ["edit-preview-tab", showPreview]]) {
    const tab = byId(id);
    tab.setAttribute("aria-selected", String(selected));
    tab.tabIndex = selected ? 0 : -1;
  }
  byId("edit-source-panel").hidden = showPreview;
  byId("edit-preview-panel").hidden = !showPreview;
  if (showPreview) renderPreview(byId("edit-preview-panel"), byId("edit-content").value);
}

async function openEditor(path) {
  const dialog = byId("edit-dialog");
  state.editing = null;
  const request = ++state.editRequest;
  byId("edit-path").textContent = path;
  byId("edit-content").value = "";
  byId("edit-summary").textContent = "";
  byId("editor").hidden = true;
  byId("edit-loading").hidden = false;
  byId("submit-edit").disabled = true;
  displayError("edit-error");
  selectEditorTab(false);
  dialog.showModal();
  try {
    const data = await api("/api/note?path=" + encodeURIComponent(path));
    if (request !== state.editRequest || !dialog.open) return;
    state.editing = data;
    byId("edit-content").value = data.content;
    byId("editor").hidden = false;
    byId("edit-content").focus();
  } catch (error) {
    if (request === state.editRequest && dialog.open) displayError("edit-error", error.message);
  } finally {
    if (request === state.editRequest && dialog.open) byId("edit-loading").hidden = true;
  }
}

function editChanged() {
  const changed = state.editing && byId("edit-content").value !== state.editing.content;
  byId("submit-edit").disabled = !changed;
  byId("edit-summary").textContent = changed ? "有未保存的修改" : "";
}

async function saveNote(event) {
  event.preventDefault();
  if (!state.editing) return;
  const { path, sha, content: original } = state.editing;
  const content = byId("edit-content").value;
  if (content === original) return;
  if (new Blob([content]).size > maxFileBytes) {
    displayError("edit-error", "修改后的笔记超过 8 MiB。");
    return;
  }
  const dialog = byId("edit-dialog");
  const release = setDialogBusy(dialog, "正在保存…", byId("submit-edit"));
  try {
    const result = await api("/api/note", "PUT", { path, sha, content });
    void finishMutation(dialog, "笔记修改已提交，正在等待网站更新。", result.commit);
  } catch (error) {
    const hint = error.status === 409 ? " 可以先复制本次编辑，再重新打开笔记核对最新版本。" : "";
    displayError("edit-error", error.message + hint);
  } finally {
    release();
  }
}

function openDelete(file) {
  state.deleting = file;
  byId("delete-path").textContent = file.path;
  displayError("delete-error");
  byId("delete-dialog").showModal();
}

async function deleteFile(event) {
  event.preventDefault();
  if (!state.deleting) return;
  const { path, sha } = state.deleting;
  const dialog = byId("delete-dialog");
  const release = setDialogBusy(dialog, "正在删除…", byId("submit-delete"));
  try {
    const result = await api("/api/note", "DELETE", { path, sha });
    void finishMutation(dialog, "删除已提交，网站将在部署后更新。", result.commit);
  } catch (error) {
    displayError("delete-error", error.message + (error.status === 409 ? " 请先重新读取文件列表。" : ""));
  } finally {
    release();
  }
}

for (const dialog of document.querySelectorAll("dialog")) {
  dialog.addEventListener("cancel", (event) => {
    if (pendingDialogs.has(dialog)) event.preventDefault();
  });
  for (const button of dialog.querySelectorAll("[data-close]")) {
    button.addEventListener("click", () => closeDialog(dialog));
  }
}
byId("edit-dialog").addEventListener("close", () => { ++state.editRequest; });
byId("retry-login").addEventListener("click", checkSession);
byId("refresh-files").addEventListener("click", loadFiles);
byId("files-retry").addEventListener("click", loadFiles);
byId("file-search").addEventListener("input", renderFiles);
byId("open-upload").addEventListener("click", openUpload);
byId("upload-form").addEventListener("submit", upload);
byId("edit-form").addEventListener("submit", saveNote);
byId("delete-form").addEventListener("submit", deleteFile);
byId("edit-content").addEventListener("input", editChanged);
byId("logout-button").addEventListener("click", async (event) => {
  const button = event.currentTarget;
  button.disabled = true;
  try {
    await api("/auth/logout", "POST");
    state.files = [];
    state.categories = [];
    state.activeCategory = "";
    byId("file-search").value = "";
    notice("");
    gate("已退出登录。", { login: true });
  } catch (error) {
    notice(error.message, "", true);
  } finally {
    button.disabled = false;
  }
});

for (const [buttonId, inputId, folder] of [
  ["pick-files", "file-input", false],
  ["pick-folder", "folder-input", true],
]) {
  const button = byId(buttonId);
  const input = byId(inputId);
  if (folder) button.hidden = !("webkitdirectory" in input);
  button.addEventListener("click", () => input.click());
  input.addEventListener("change", () => {
    addFiles(Array.from(input.files), folder);
    input.value = "";
  });
}

const drop = byId("drop-zone");
drop.addEventListener("dragover", (event) => {
  event.preventDefault();
  drop.setAttribute("data-over", "");
});
drop.addEventListener("dragleave", (event) => {
  if (!event.relatedTarget || !drop.contains(event.relatedTarget)) drop.removeAttribute("data-over");
});
drop.addEventListener("drop", (event) => {
  event.preventDefault();
  drop.removeAttribute("data-over");
  addFiles(Array.from(event.dataTransfer.files));
});

for (const [id, preview] of [["edit-source-tab", false], ["edit-preview-tab", true]]) {
  const tab = byId(id);
  tab.addEventListener("click", () => selectEditorTab(preview));
  tab.addEventListener("keydown", (event) => {
    if (!["ArrowLeft", "ArrowRight", "Home", "End"].includes(event.key)) return;
    event.preventDefault();
    const showPreview = event.key === "Home" ? false : event.key === "End" ? true : !preview;
    selectEditorTab(showPreview);
    byId(showPreview ? "edit-preview-tab" : "edit-source-tab").focus();
  });
}

checkSession();
