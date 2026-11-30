import { createHash } from 'node:crypto';
import { readFile } from 'node:fs/promises';
import { setTimeout as sleep } from 'node:timers/promises';

const probeDelays = [0, 3_000, 6_000, 12_000, 24_000, 30_000];
const requestTimeout = 12_000;

async function readJsonFile(file, description) {
  try {
    return JSON.parse(await readFile(file, 'utf8'));
  } catch {
    throw new Error(`Could not read ${description}.`);
  }
}

export function readFirebaseConfig() {
  let config;
  try {
    config = JSON.parse(process.env.FIREBASE_WEB_CONFIG ?? '');
  } catch {
    throw new Error('Set FIREBASE_WEB_CONFIG to valid Firebase Web config JSON.');
  }

  if (typeof config?.apiKey !== 'string' || !config.apiKey.trim()) {
    throw new Error('FIREBASE_WEB_CONFIG must include apiKey.');
  }

  const database = requireHttpsUrl(config.databaseURL, 'Firebase databaseURL');
  const firebaseDomain = /\.(firebaseio\.com|firebasedatabase\.app)$/i;
  if (!firebaseDomain.test(database.hostname) || database.port || database.pathname !== '/') {
    throw new Error('Firebase databaseURL must be the Realtime Database root URL.');
  }

  return { apiKey: config.apiKey, database };
}

function requireHttpsUrl(value, description) {
  let url;
  try {
    url = new URL(value);
  } catch {
    throw new Error(`${description} must be a valid HTTPS URL.`);
  }

  if (url.protocol !== 'https:' || url.username || url.password || url.search || url.hash) {
    throw new Error(`${description} must be a plain HTTPS URL.`);
  }

  return url;
}

function validateVersion(version) {
  const { buildId, manifestPath, sourceCommit, generatedAt, schemaVersion, releaseOrder, filesCount } = version ?? {};
  const valid =
    schemaVersion === 1 &&
    typeof buildId === 'string' &&
    /^[a-f0-9]{64}$/.test(buildId) &&
    manifestPath === `manifest.${buildId}.json` &&
    typeof sourceCommit === 'string' &&
    /^[a-f0-9]{40}$/.test(sourceCommit) &&
    typeof generatedAt === 'string' &&
    /^\d{4}-\d{2}-\d{2}T\d{2}:\d{2}:\d{2}\.\d{3}Z$/.test(generatedAt) &&
    Number.isFinite(Date.parse(generatedAt)) &&
    Number.isSafeInteger(releaseOrder) &&
    releaseOrder >= 0 &&
    Number.isSafeInteger(filesCount) &&
    filesCount >= 0;

  if (!valid) {
    throw new Error('dist/version.json contains invalid release metadata.');
  }

  return { buildId, manifestPath, sourceCommit, generatedAt, schemaVersion, releaseOrder, filesCount };
}

function sha256(bytes) {
  return createHash('sha256').update(bytes).digest('hex');
}

async function verifyPages(url, expectedHash) {
  for (const delay of probeDelays) {
    if (delay) await sleep(delay);

    try {
      const response = await fetch(url, {
        cache: 'no-store',
        redirect: 'error',
        signal: AbortSignal.timeout(requestTimeout),
      });

      if (response.ok) {
        const bytes = Buffer.from(await response.arrayBuffer());
        if (sha256(bytes) === expectedHash) return;
      }
    } catch {
      // A new Pages deployment can take time to reach the public edge.
    }
  }

  throw new Error('The published GitHub Pages manifest could not be verified. Firebase was left unchanged.');
}

export async function firebaseRequest(url, options, description) {
  let response;
  try {
    response = await fetch(url, {
      ...options,
      headers: { 'Content-Type': 'application/json', ...options.headers },
      redirect: 'error',
      signal: AbortSignal.timeout(requestTimeout),
    });
  } catch {
    throw new Error(`${description} failed before a response was received.`);
  }

  if (!response.ok) {
    throw new Error(`${description} failed with HTTP ${response.status}.`);
  }

  return response;
}

export async function getPublisherToken(apiKey, email, password) {
  const signIn = new URL('https://identitytoolkit.googleapis.com/v1/accounts:signInWithPassword');
  signIn.searchParams.set('key', apiKey);
  const response = await firebaseRequest(signIn, {
    method: 'POST',
    body: JSON.stringify({ email, password, returnSecureToken: true }),
  }, 'Firebase publisher sign-in');

  let token;
  try {
    token = (await response.json()).idToken;
  } catch {
    throw new Error('Firebase publisher sign-in returned invalid JSON.');
  }

  if (typeof token !== 'string' || !token) {
    throw new Error('Firebase publisher sign-in returned no ID token.');
  }

  return token;
}

async function publishFirebase() {
  const { FIREBASE_PUBLISHER_EMAIL: email, FIREBASE_PUBLISHER_PASSWORD: password, PAGES_URL } = process.env;
  if (!email || !password) {
    throw new Error('Set FIREBASE_PUBLISHER_EMAIL and FIREBASE_PUBLISHER_PASSWORD.');
  }

  const { apiKey, database } = readFirebaseConfig();
  const pages = requireHttpsUrl(PAGES_URL, 'PAGES_URL');
  if (!pages.pathname.endsWith('/')) pages.pathname += '/';

  const version = validateVersion(await readJsonFile('dist/version.json', 'dist/version.json'));
  const manifest = await readFile(`dist/${version.manifestPath}`);
  await verifyPages(new URL(version.manifestPath, pages), sha256(manifest));

  const release = new URL('releases/latest.json', database);
  release.searchParams.set('auth', await getPublisherToken(apiKey, email, password));
  await firebaseRequest(release, {
    method: 'PUT',
    body: JSON.stringify(version),
  }, 'Firebase release publication');

  console.log(`Published Firebase release ${version.buildId.slice(0, 12)}.`);
}

if (import.meta.main) {
  try {
    await publishFirebase();
  } catch (error) {
    console.error(`Firebase notification failed. ${error.message}`);
    process.exitCode = 1;
  }
}
