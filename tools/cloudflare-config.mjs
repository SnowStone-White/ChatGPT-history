import { writeFile } from "node:fs/promises";

const {
  CLOUDFLARE_PAGES_PROJECT: name,
  CLOUDFLARE_PRIVATE_D1_ID: databaseId,
  CLOUDFLARE_PRIVATE_KV_ID: namespaceId,
} = process.env;

if (!/^[a-z0-9](?:[a-z0-9-]{0,48}[a-z0-9])?$/u.test(name ?? "")
    || !/^[a-f0-9]{8}(?:-[a-f0-9]{4}){3}-[a-f0-9]{12}$/u.test(databaseId ?? "")
    || !/^[a-f0-9]{32}$/u.test(namespaceId ?? "")) {
  throw new Error("Set the Cloudflare Pages project name, D1 database ID and KV namespace ID.");
}

const config = {
  name,
  compatibility_date: "2025-12-01",
  pages_build_output_dir: "dist-cloudflare",
  vars: { PRIVATE_API_ONLY: process.env.NOTES_CLOUDFLARE_BUILD === "1" ? "0" : "1" },
  d1_databases: [{ binding: "PRIVATE_DB", database_name: `${name}-auth`, database_id: databaseId }],
  kv_namespaces: [{ binding: "PRIVATE_NOTES", id: namespaceId }],
};

await writeFile(new URL("../wrangler.json", import.meta.url), JSON.stringify(config, null, 2) + "\n");
