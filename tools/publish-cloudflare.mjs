import { createHash, randomUUID } from "node:crypto";
import { preparePrivateLibrary } from "./publish-private.mjs";

async function publish(repository) {
  const origin = new URL(process.env.CLOUDFLARE_PRIVATE_URL ?? "");
  const key = process.env.CLOUDFLARE_PRIVATE_PUBLISH_KEY;
  if (origin.protocol !== "https:" || !origin.hostname.endsWith(".pages.dev") || origin.port
      || origin.pathname !== "/" || origin.search || origin.hash || origin.username || origin.password
      || !/^[A-Za-z0-9_-]{43}$/u.test(key ?? "")) {
    throw new Error("Set the Cloudflare Pages HTTPS origin and private publisher key.");
  }
  const endpoint = new URL("/api/private/publish/", origin);
  const { index, items } = await preparePrivateLibrary(repository);
  const revision = createHash("sha256").update(randomUUID()).digest("hex");
  const version = `versions/${revision}`;

  async function request(path, method = "GET", value) {
    const headers = { Authorization: `Bearer ${key}` };
    const body = value === undefined ? undefined : JSON.stringify(value);
    if (body !== undefined) headers["Content-Type"] = "application/json";
    const response = await fetch(new URL(path, endpoint), {
      method, body, headers, redirect: "error", signal: AbortSignal.timeout(60_000),
    });
    if (!response.ok) throw new Error(`Cloudflare private publication returned HTTP ${response.status}.`);
    return response.json();
  }

  async function removeVersion(id) {
    if (!/^[a-f0-9]{64}$/u.test(id ?? "")) return;
    let cursor = null;
    do {
      const query = cursor ? "?" + new URLSearchParams({ cursor }) : "";
      ({ cursor } = await request(`versions/${id}${query}`, "DELETE"));
    } while (cursor);
  }

  const { id: previous } = await request("current");
  let result;
  try {
    for (const { id, item, markup } of items) {
      await request(`${version}/items/${id}`, "PUT", item);
      if (markup) await request(`${version}/views/${id}`, "PUT", markup);
    }
    await request(`${version}/index`, "PUT", { entries: index });
    result = await request("current", "PUT", { id: revision, previous });
  } catch (error) {
    // The pointer write might have committed even when its response did not arrive.
    try {
      const current = await request("current");
      if (current.id !== revision) await removeVersion(revision);
    } catch {}
    throw error;
  }

  try {
    await removeVersion(result.cleanup);
  } catch {
    console.warn("Published successfully. Cloudflare could not remove an older private version.");
  }
  console.log("Published the private library to Cloudflare.");
}

try {
  if (process.argv.length !== 3) throw new Error("Pass the path to the separate private checkout.");
  await publish(process.argv[2]);
} catch (error) {
  console.error(error.code || error.cmd ? "The private checkout could not be read." : error.message);
  process.exitCode = 1;
}
