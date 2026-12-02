CREATE TABLE IF NOT EXISTS owner_sessions (
  token_hash TEXT PRIMARY KEY,
  expires_at INTEGER NOT NULL
);

CREATE INDEX IF NOT EXISTS owner_sessions_expiry ON owner_sessions(expires_at);

CREATE TABLE IF NOT EXISTS private_release (
  slot INTEGER PRIMARY KEY CHECK (slot = 1),
  current_id TEXT NOT NULL,
  previous_id TEXT
);
