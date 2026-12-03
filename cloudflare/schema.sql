CREATE TABLE IF NOT EXISTS owner_sessions (
  token_hash TEXT PRIMARY KEY,
  expires_at INTEGER NOT NULL
);

CREATE INDEX IF NOT EXISTS owner_sessions_expiry ON owner_sessions(expires_at);

CREATE TABLE IF NOT EXISTS owner_password (
  slot INTEGER PRIMARY KEY CHECK (slot = 1),
  verifier TEXT NOT NULL
);

CREATE TABLE IF NOT EXISTS owner_login_attempts (
  bucket TEXT PRIMARY KEY,
  window_end INTEGER NOT NULL,
  attempts INTEGER NOT NULL
);

CREATE INDEX IF NOT EXISTS owner_login_attempts_expiry ON owner_login_attempts(window_end);

CREATE TABLE IF NOT EXISTS private_release (
  slot INTEGER PRIMARY KEY CHECK (slot = 1),
  current_id TEXT NOT NULL,
  previous_id TEXT
);
