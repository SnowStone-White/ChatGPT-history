import { mkdir, writeFile } from "node:fs/promises";
import { fileURLToPath } from "node:url";
import { build } from "esbuild";

const outputDirectory = new URL("../.build/", import.meta.url);
const outputFile = new URL("firebase-release.js", outputDirectory);
const privateOutputFile = new URL("firebase-private.js", outputDirectory);
await mkdir(outputDirectory, { recursive: true });

const raw = process.env.FIREBASE_WEB_CONFIG?.trim();
if (!raw) {
  await writeFile(outputFile, "export function subscribeToRelease() { return null; }\n");
  await writeFile(privateOutputFile, "export const configured = false;\n");
} else {
  const publicKeys = ["apiKey", "authDomain", "databaseURL", "projectId", "storageBucket", "messagingSenderId", "appId", "measurementId"];
  const input = JSON.parse(raw);
  if (!input || typeof input !== "object" || Array.isArray(input)) {
    throw new Error("FIREBASE_WEB_CONFIG must be a JSON object.");
  }
  const config = Object.fromEntries(
    publicKeys.filter((key) => typeof input[key] === "string").map((key) => [key, input[key]])
  );
  if (!config.apiKey || !config.appId || !config.projectId || !config.databaseURL) {
    throw new Error("FIREBASE_WEB_CONFIG requires apiKey, appId, projectId and databaseURL.");
  }
  const database = new URL(config.databaseURL);
  if (database.protocol !== "https:" || database.username || database.password || database.port
      || database.pathname !== "/" || database.search || database.hash
      || !/\.(?:firebaseio\.com|firebasedatabase\.app)$/.test(database.hostname)) {
    throw new Error("databaseURL must be the HTTPS URL of the Firebase Realtime Database.");
  }
  await Promise.all([[outputFile, "firebase-release.mjs"], [privateOutputFile, "firebase-private.mjs"]].map(([output, entry]) => build({
    entryPoints: [fileURLToPath(new URL(entry, import.meta.url))],
    outfile: fileURLToPath(output),
    bundle: true,
    minify: true,
    platform: "browser",
    format: "esm",
    target: "es2022",
    define: { FIREBASE_WEB_CONFIG: JSON.stringify(config) }
  })));
}
