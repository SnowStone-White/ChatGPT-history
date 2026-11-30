import { execFileSync } from "node:child_process";
import { createHash, randomUUID } from "node:crypto";
import { realpathSync } from "node:fs";
import { posix as path } from "node:path";
import GithubSlugger from "github-slugger";
import katex from "katex";
import { parse } from "parse5";
import { firebaseRequest, getPublisherToken, readFirebaseConfig } from "./publish-release.mjs";
import { renderNote, renderPrivateReading } from "./render-note.mjs";

const markdown = /\.(md|markdown)$/i;
const html = /\.html?$/i;
const imageTypes = { png: "image/png", jpg: "image/jpeg", jpeg: "image/jpeg", gif: "image/gif", webp: "image/webp", avif: "image/avif" };
const allowedElements = new Set("a abbr b blockquote br caption code dd del details div dl dt em figcaption figure h1 h2 h3 h4 h5 h6 hr i img kbd li mark ol p pre s samp section small span strong sub summary sup table tbody td th thead tr ul var wbr".split(" "));
const skipElements = new Set("button script style iframe object embed template noscript video audio svg form input select textarea".split(" "));
const voidElements = new Set(["br", "hr", "img", "wbr"]);
const hash = (data) => createHash("sha256").update(data).digest("hex");
const escape = (value) => value.replace(/[&<>"']/g, (char) => ({ "&": "&amp;", "<": "&lt;", ">": "&gt;", '"': "&quot;", "'": "&#39;" })[char]);

function collect(repoPath) {
  const checkout = realpathSync(repoPath);
  const git = (args, options) => execFileSync("git", args, { cwd: checkout, maxBuffer: 16 * 1024 * 1024, ...options });
  if (realpathSync(git(["rev-parse", "--show-toplevel"], { encoding: "utf8" }).trim()) === realpathSync(new URL("../", import.meta.url))) {
    throw new Error("Use a separate checkout for confidential notes.");
  }
  return git(["ls-tree", "-rz", "HEAD", "--", "notes/"], { encoding: "utf8" }).split("\0").filter(Boolean).map(entry => {
    const [, oid, sourcePath] = /^100(?:644|755) blob ([a-f0-9]+)\t([^\r\n]+)$/.exec(entry) ?? [];
    if (!oid || sourcePath.split("/").some(part => part.startsWith("."))) throw new Error("Only ordinary, visible files are supported under the private notes directory.");
    const name = path.basename(sourcePath);
    const type = markdown.test(name) ? "markdown" : html.test(name) ? "html" : "attachment";
    return { id: hash(sourcePath), type, name, sourcePath, bytes: git(["cat-file", "blob", oid]) };
  });
}

function resolvePrivateLink(file, files, value, isImage) {
  const url = value.trim();
  if (!url || url.includes("\\") || url.startsWith("//")) return undefined;
  if (url.startsWith("#")) return isImage ? undefined : url;
  if (/^data:image\/(?:png|jpe?g|gif|webp|avif);base64,[a-z\d+/]+={0,2}$/i.test(url)) return isImage ? url : undefined;
  if (/^[a-z][a-z\d+.-]*:/i.test(url)) return !isImage && /^https?:\/\//i.test(url) ? url : undefined;
  try {
    const relative = new URL(url, "https://notes.invalid/" + file.sourcePath.split("/").map(encodeURIComponent).join("/"));
    const target = files.get(relative.pathname.slice(1).split("/").map(decodeURIComponent).join("/"));
    if (!target) return undefined;
    if (isImage) return imageTypes[path.extname(target.name).slice(1).toLowerCase()] ? "about:blank#private-image-" + target.id : undefined;
    return "./private.html?" + (target.type === "attachment" ? "file=" : "note=") + target.id + relative.hash;
  } catch {
    return undefined;
  }
}

function renderHtml(source, title, resolveLink) {
  const body = parse(source).childNodes.find(node => node.nodeName === "html").childNodes.find(node => node.nodeName === "body");
  const outline = [];
  const slugger = new GithubSlugger();
  slugger.slug("note-reader-body");
  const text = (node) => node.value ?? (node.childNodes ?? []).map(text).join("");

  function render(node, literal = false) {
    if (node.nodeName === "#text") {
      if (literal) return escape(node.value);
      return node.value.split(/(\\\([\s\S]+?\\\)|\\\[[\s\S]+?\\\])/).map((part, index) => index % 2
        ? katex.renderToString(part.slice(2, -2), { displayMode: part.startsWith("\\["), output: "mathml", trust: false, throwOnError: false })
        : escape(part)).join("");
    }
    const name = node.tagName;
    if (skipElements.has(name) || (node.namespaceURI && node.namespaceURI !== "http://www.w3.org/1999/xhtml")) return "";
    const children = () => (node.childNodes ?? []).map(child => render(child, literal || name === "code" || name === "pre")).join("");
    if (!allowedElements.has(name)) return children();
    const attr = (key) => node.attrs.find(item => item.name === key)?.value;
    if (/^h[1-6]$/.test(name)) {
      const label = text(node).trim();
      if (label) {
        const id = slugger.slug(label) || slugger.slug("section");
        outline.push({ id, level: Number(name[1]), labelHtml: escape(label) });
        return "<" + name + ' id="' + escape(id) + '" tabindex="-1">' + children() + "</" + name + ">";
      }
    }
    const key = name === "a" ? "href" : name === "img" ? "src" : null;
    const value = key && attr(key);
    const resolved = value && resolveLink(value, name === "img");
    const link = resolved ? " " + key + '="' + escape(resolved) + '"' : "";
    const image = name === "img" ? ' alt="' + escape(attr("alt") ?? "") + '" loading="lazy" decoding="async"' : "";
    return "<" + name + link + image + ">" + (voidElements.has(name) ? "" : children() + "</" + name + ">");
  }

  return renderPrivateReading({ heading: "<h1>" + escape(title) + "</h1>", outline, body: render(body), format: "HTML" });
}

export async function preparePrivateLibrary(repoPath) {
  const sources = collect(repoPath);
  const files = new Map(sources.map(file => [file.sourcePath, file]));
  const items = [];
  const index = [];
  for (const file of sources) {
    const title = file.type === "attachment" ? file.name : path.basename(file.name, path.extname(file.name));
    index.push({ id: file.id, title, type: file.type, folder: path.dirname(file.sourcePath).slice("notes".length + 1) });
    const item = { name: file.name, type: file.type, bytes: file.bytes.toString("base64") };
    const resolveLink = (value, isImage) => resolvePrivateLink(file, files, value, isImage);
    let markup;
    if (file.type === "markdown") {
      markup = await renderNote({ sourcePath: file.sourcePath, markdown: file.bytes.toString("utf8"), resolveLink });
    }
    if (file.type === "html") markup = renderHtml(file.bytes.toString("utf8"), title, resolveLink);
    if ([...Object.values(item), markup ?? ""].some(value => Buffer.byteLength(value) > 9_500_000)) {
      throw new Error("A private file exceeds the size supported by the Realtime Database publisher.");
    }
    items.push({ id: file.id, item, markup });
  }
  return { index, items };
}

async function publish(repoPath) {
  const { index, items } = await preparePrivateLibrary(repoPath);
  const { FIREBASE_PRIVATE_PUBLISHER_EMAIL: email, FIREBASE_PRIVATE_PUBLISHER_PASSWORD: password } = process.env;
  if (!email || !password) throw new Error("Set the Firebase private publisher credentials.");
  const { apiKey, database } = readFirebaseConfig();
  const token = await getPublisherToken(apiKey, email, password);
  const request = (resource, method, body, headers) => {
    const url = new URL("privateLibrary/" + resource + ".json", database);
    url.searchParams.set("auth", token);
    return firebaseRequest(url, { method, body, headers }, "Private library publication");
  };

  const revision = hash(randomUUID());
  const pointer = await request("current", "GET", undefined, { "X-Firebase-ETag": "true" });
  const etag = pointer.headers.get("etag");
  if (!etag) throw new Error("Firebase did not return the private version checksum.");
  const previous = (await pointer.json())?.id;
  try {
    for (const { id, item, markup } of items) {
      await request("versions/" + revision + "/items/" + id, "PUT", JSON.stringify(item));
      if (markup) await request("versions/" + revision + "/views/" + id, "PUT", JSON.stringify(markup));
    }
    await request("versions/" + revision + "/index", "PUT", JSON.stringify({ entries: index }));
    await request("current", "PUT", JSON.stringify({ id: revision }), { "If-Match": etag });
  } catch (error) {
    // Keep uploaded items if the final write reached Firebase but its response was lost.
    try {
      const current = await (await request("current", "GET")).json();
      if (current?.id !== revision) await request("versions/" + revision, "DELETE");
    } catch {}
    throw error;
  }
  if (/^[a-f0-9]{64}$/.test(previous ?? "")) {
    try {
      await request("versions/" + previous, "DELETE");
    } catch {
      console.warn("Published successfully. The previous private version could not be removed.");
    }
  }
  console.log("Published the private library.");
}

if (import.meta.main) {
  try {
    if (process.argv.length !== 3) throw new Error("Pass the path to the separate private checkout.");
    await publish(process.argv[2]);
  } catch (error) {
    // Child-process errors can include private filenames and data.
    console.error(error.code || error.cmd ? "The private checkout could not be read." : error.message);
    process.exitCode = 1;
  }
}
