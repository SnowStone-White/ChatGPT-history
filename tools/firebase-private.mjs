import { initializeApp } from "firebase/app";
import { browserSessionPersistence, initializeAuth, onAuthStateChanged, signInWithEmailAndPassword, signOut } from "firebase/auth";

const app = initializeApp(FIREBASE_WEB_CONFIG, "private-notes");
const auth = initializeAuth(app, { persistence: browserSessionPersistence });

export const configured = true;
export const observeSignIn = (callback) => onAuthStateChanged(auth, callback);
export const signIn = (email, password) => signInWithEmailAndPassword(auth, email, password);
export const signOutOwner = () => signOut(auth);

export async function hasSignedInUser() {
  await auth.authStateReady();
  return Boolean(auth.currentUser);
}

export class PrivateAccessDenied extends Error {}

async function read(path) {
  await auth.authStateReady();
  const user = auth.currentUser;
  if (!user) throw new PrivateAccessDenied();
  const token = await user.getIdToken();
  if (auth.currentUser !== user) throw new PrivateAccessDenied();
  const url = new URL(`privateLibrary/${path}.json`, FIREBASE_WEB_CONFIG.databaseURL);
  url.searchParams.set("auth", token);
  const response = await fetch(url, {
    cache: "no-store",
    redirect: "error",
    referrerPolicy: "no-referrer",
    signal: AbortSignal.timeout(12_000),
  });
  if (response.status === 401 || response.status === 403) throw new PrivateAccessDenied();
  if (!response.ok) throw new Error("无法读取保密内容。");
  const value = await response.json();
  if (auth.currentUser !== user) throw new PrivateAccessDenied();
  return value;
}

function checkedId(id) {
  if (typeof id !== "string" || id.length !== 64 || !/^[a-f0-9]{64}$/.test(id)) throw new Error("笔记地址无效。");
  return id;
}

// Even an absent node under versions is protected by the owner's read rule.
export const verifyOwnerAccess = () => read("versions/_access");
export const readCurrent = () => read("current");
export const readIndex = (release) => read(`versions/${checkedId(release)}/index`);
export const readNote = (release, id) => read(`versions/${checkedId(release)}/views/${checkedId(id)}`);
export const readItem = (release, id) => read(`versions/${checkedId(release)}/items/${checkedId(id)}`);
