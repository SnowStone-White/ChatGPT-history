import { BRANCH, REPOSITORY } from "./notebook-paths.mjs";

const API = "https://api.github.com";
const REPO_PATH = "/repos/" + REPOSITORY;
const encoder = new TextEncoder();
const refPath = "/git/ref/heads/" + BRANCH;
let currentInstallationToken;

export class GitHubError extends Error {
  constructor(status, stage) {
    super("GitHub request failed");
    this.status = status;
    this.stage = stage;
  }
}

export function encodeBase64(bytes) {
  if (typeof bytes.toBase64 === "function") return bytes.toBase64();
  let binary = "";
  for (let offset = 0; offset < bytes.length; offset += 16_384) {
    binary += String.fromCharCode(...bytes.subarray(offset, offset + 16_384));
  }
  return btoa(binary);
}

export function encodeBase64Url(bytes) {
  return encodeBase64(bytes).replace(/\+/gu, "-").replace(/\//gu, "_").replace(/=+$/u, "");
}

export function decodeBase64(value) {
  if (typeof Uint8Array.fromBase64 === "function") return Uint8Array.fromBase64(value);
  return Uint8Array.from(atob(value), char => char.charCodeAt(0));
}

export function decodeBase64Url(value) {
  return decodeBase64(value.replace(/-/gu, "+").replace(/_/gu, "/"));
}

function der(tag, bytes) {
  let length = [bytes.length];
  if (bytes.length >= 128) {
    const encoded = [];
    for (let value = bytes.length; value; value = Math.floor(value / 256)) encoded.unshift(value % 256);
    length = [128 + encoded.length, ...encoded];
  }
  const output = new Uint8Array(1 + length.length + bytes.length);
  output.set([tag, ...length]);
  output.set(bytes, 1 + length.length);
  return output;
}

function pkcs8(bytes) {
  const rsaHeaders = [0x02, 0x01, 0x00, 0x30, 0x0d, 0x06, 0x09, 0x2a, 0x86, 0x48,
    0x86, 0xf7, 0x0d, 0x01, 0x01, 0x01, 0x05, 0x00];
  const key = der(0x04, bytes);
  const body = new Uint8Array(rsaHeaders.length + key.length);
  body.set(rsaHeaders);
  body.set(key, rsaHeaders.length);
  return der(0x30, body);
}

async function appJwt(env) {
  const pem = env.GITHUB_APP_PRIVATE_KEY.trim()
    .match(/^-----BEGIN (RSA PRIVATE KEY|PRIVATE KEY)-----([\s\S]+)-----END \1-----$/u);
  if (!pem) throw new Error("Invalid GitHub App key format");
  const bytes = decodeBase64(pem[2].replace(/\s/gu, ""));
  const key = await crypto.subtle.importKey("pkcs8", pem[1] === "RSA PRIVATE KEY" ? pkcs8(bytes) : bytes,
    { name: "RSASSA-PKCS1-v1_5", hash: "SHA-256" }, false, ["sign"]);
  const time = Math.floor(Date.now() / 1000);
  const header = encodeBase64Url(encoder.encode(JSON.stringify({ alg: "RS256", typ: "JWT" })));
  const claims = encodeBase64Url(encoder.encode(JSON.stringify({
    iss: env.GITHUB_APP_CLIENT_ID, iat: time - 60, exp: time + 540,
  })));
  const message = header + "." + claims;
  return message + "." + encodeBase64Url(new Uint8Array(
    await crypto.subtle.sign("RSASSA-PKCS1-v1_5", key, encoder.encode(message)),
  ));
}

async function github(path, token, options = {}) {
  const { method = "GET", data, stage = "read" } = options;
  const response = await fetch(API + path, {
    method, redirect: "error", signal: AbortSignal.timeout(15_000),
    headers: {
      Authorization: "Bearer " + token,
      Accept: "application/vnd.github+json",
      "Content-Type": "application/json",
      "X-GitHub-Api-Version": "2022-11-28",
      "User-Agent": "ChatGPT-history-admin",
    },
    body: data === undefined ? undefined : JSON.stringify(data),
  });
  if (!response.ok) throw new GitHubError(response.status, stage);
  return response.json();
}

export async function getGitHubIdentity(token) {
  return github("/user", token);
}

async function installationToken(env) {
  if (currentInstallationToken?.installation === env.GITHUB_INSTALLATION_ID
      && currentInstallationToken.clientId === env.GITHUB_APP_CLIENT_ID
      && currentInstallationToken.expires > Date.now() + 90_000) {
    return currentInstallationToken.token;
  }
  const entry = await github("/app/installations/" + env.GITHUB_INSTALLATION_ID + "/access_tokens", await appJwt(env), {
    method: "POST", data: { repositories: [REPOSITORY.split("/")[1]], permissions: { contents: "write" } },
    stage: "installation",
  });
  if (typeof entry.token !== "string" || !entry.token || !Number.isFinite(Date.parse(entry.expires_at))) {
    throw new Error("Invalid GitHub installation token response");
  }
  currentInstallationToken = {
    installation: env.GITHUB_INSTALLATION_ID,
    clientId: env.GITHUB_APP_CLIENT_ID,
    token: entry.token,
    expires: Date.parse(entry.expires_at),
  };
  return entry.token;
}

export function createRepository(env) {
  async function send(path, options) {
    return github(REPO_PATH + path, await installationToken(env), options);
  }

  async function head() {
    return (await send(refPath)).object.sha;
  }

  return {
    async snapshot() {
      const commit = await head();
      const tree = (await send("/git/commits/" + commit)).tree.sha;
      const index = await send("/git/trees/" + tree + "?recursive=1");
      if (index.truncated || !Array.isArray(index.tree)) throw new GitHubError(413, "tree");
      return { head: commit, tree, entries: index.tree };
    },

    async markdown(sha) {
      const blob = await send("/git/blobs/" + sha);
      if (blob.encoding !== "base64" || typeof blob.content !== "string") {
        throw new GitHubError(422, "read");
      }
      try {
        return new TextDecoder("utf-8", { fatal: true }).decode(decodeBase64(blob.content.replace(/\s/gu, "")));
      } catch {
        throw new GitHubError(422, "read");
      }
    },

    async commit(snapshot, changes, message) {
      const treeChanges = [];
      for (const change of changes) {
        let sha = null;
        if (change.bytes) {
          const blob = await send("/git/blobs", {
            method: "POST", data: { content: encodeBase64(await change.bytes()), encoding: "base64" }, stage: "blob",
          });
          sha = blob.sha;
        }
        treeChanges.push({ path: change.path, mode: change.mode ?? "100644", type: "blob", sha });
      }
      const tree = await send("/git/trees", {
        method: "POST", data: { base_tree: snapshot.tree, tree: treeChanges }, stage: "tree",
      });
      const commit = await send("/git/commits", {
        method: "POST", data: { message, tree: tree.sha, parents: [snapshot.head] }, stage: "commit",
      });

      if (await head() !== snapshot.head) throw new GitHubError(409, "ref");
      await send("/git/refs/heads/" + BRANCH, {
        method: "PATCH", data: { sha: commit.sha, force: false }, stage: "ref",
      });
      return commit.sha;
    },
  };
}
