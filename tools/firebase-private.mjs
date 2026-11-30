import { initializeApp } from "firebase/app";
import { browserSessionPersistence, initializeAuth, onAuthStateChanged, signInWithEmailAndPassword, signOut } from "firebase/auth";

const app = initializeApp(FIREBASE_WEB_CONFIG, "private-notes");
const auth = initializeAuth(app, { persistence: browserSessionPersistence });

export const configured = true;
export const observeSignIn = (callback) => onAuthStateChanged(auth, callback);
export const signIn = (email, password) => signInWithEmailAndPassword(auth, email, password);
export const signOutOwner = () => signOut(auth);

async function read(path) {
  await auth.authStateReady();
  if (!auth.currentUser) throw new Error("需要站主登录。");
  const url = new URL(`privateLibrary/${path}.json`, FIREBASE_WEB_CONFIG.databaseURL);
  url.searchParams.set("auth", await auth.currentUser.getIdToken());
  const response = await fetch(url, { cache: "no-store", referrerPolicy: "no-referrer", signal: AbortSignal.timeout(12_000) });
  if (!response.ok) throw new Error("无法读取保密内容。");
  return response.json();
}

function checkedId(id) {
  if (typeof id !== "string" || !/^[a-f0-9]{64}$/.test(id)) throw new Error("笔记地址无效。");
  return id;
}

export const readCurrent = () => read("current");
export const readIndex = (release) => read(`versions/${checkedId(release)}/index`);
export const readNote = (release, id) => read(`versions/${checkedId(release)}/views/${checkedId(id)}`);
export const readItem = (release, id) => read(`versions/${checkedId(release)}/items/${checkedId(id)}`);
