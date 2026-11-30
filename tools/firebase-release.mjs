import { initializeApp } from "firebase/app";
import { getDatabase, onValue, ref } from "firebase/database";

export function subscribeToRelease(onRelease, onConnection) {
  const app = initializeApp(FIREBASE_WEB_CONFIG);
  const database = getDatabase(app);
  const stopRelease = onValue(ref(database, "releases/latest"), (snapshot) => {
    if (snapshot.exists()) onRelease(snapshot.val());
  }, () => onConnection("unavailable"));
  const stopConnection = onValue(ref(database, ".info/connected"), (snapshot) => {
    onConnection(snapshot.val() === true ? "connected" : "disconnected");
  });
  return () => {
    stopRelease();
    stopConnection();
  };
}
