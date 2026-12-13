CREATE TABLE IF NOT EXISTS aura_offer_quotes (
  approval_id TEXT PRIMARY KEY NOT NULL CHECK (length(approval_id) = 64),
  event_id TEXT NOT NULL CHECK (length(event_id) BETWEEN 1 AND 96),
  event_terms_sha256 TEXT NOT NULL CHECK (length(event_terms_sha256) = 64),
  yes_stake TEXT NOT NULL CHECK (length(yes_stake) BETWEEN 1 AND 20),
  no_stake TEXT NOT NULL CHECK (length(no_stake) BETWEEN 1 AND 20),
  maker_key TEXT NOT NULL CHECK (length(maker_key) = 64),
  observed_at_ms INTEGER NOT NULL CHECK (observed_at_ms >= 0),
  expires_at_ms INTEGER NOT NULL CHECK (expires_at_ms > observed_at_ms),
  closes_at_ms INTEGER NOT NULL CHECK (closes_at_ms >= expires_at_ms)
) STRICT;

CREATE INDEX IF NOT EXISTS aura_offer_quotes_expiry ON aura_offer_quotes (expires_at_ms);
CREATE INDEX IF NOT EXISTS aura_offer_quotes_close ON aura_offer_quotes (closes_at_ms);
CREATE INDEX IF NOT EXISTS aura_offer_quotes_maker_time ON aura_offer_quotes (maker_key, observed_at_ms);
