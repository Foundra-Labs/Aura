import { readUpcomingBytes } from './aura-upcoming-evidence.mjs';

export const offerQuotesPath = '/api/aura-offer-quotes';

const format = 'foundra-aura/offer-quotes/v1';
const network = 'solana:devnet';
const bodyLimit = 16 * 1024;
const displayMs = 45_000;
const makerWindowMs = 60_000;
const makerLimit = 3;
const rowLimit = 2048;
const cleanupLimit = 128;
const feedLimit = 64;
const u64Max = (1n << 64n) - 1n;

const quoteColumns = `
  event_id AS eventId, event_terms_sha256 AS eventTermsSha256,
  yes_stake AS yesStake, no_stake AS noStake,
  observed_at_ms AS observedAtMs, expires_at_ms AS expiresAtMs
`;

const activeQuotes = `
  WITH latest AS (
    SELECT ${quoteColumns}, ROW_NUMBER() OVER (
      PARTITION BY event_id ORDER BY observed_at_ms DESC, approval_id ASC
    ) AS position
    FROM aura_offer_quotes
    WHERE expires_at_ms > ?1
  )
  SELECT eventId, eventTermsSha256, yesStake, noStake, observedAtMs, expiresAtMs
  FROM latest WHERE position = 1
  ORDER BY observedAtMs DESC, eventId ASC LIMIT ?2
`;

// An expired quote retains its approval ID until the event closes. A retry
// cannot renew the display TTL while its original approval is still usable.
const pruneClosed = `
  DELETE FROM aura_offer_quotes WHERE approval_id IN (
    SELECT approval_id FROM aura_offer_quotes
    WHERE closes_at_ms <= ?1 ORDER BY closes_at_ms ASC LIMIT ?2
  )
`;

const insertQuote = `
  INSERT INTO aura_offer_quotes (
    approval_id, event_id, event_terms_sha256, yes_stake, no_stake, maker_key,
    observed_at_ms, expires_at_ms, closes_at_ms
  )
  SELECT ?1, ?2, ?3, ?4, ?5, ?6, ?7, ?8, ?9
  WHERE (
    SELECT COUNT(*) FROM aura_offer_quotes WHERE maker_key = ?6 AND observed_at_ms > ?10
  ) < ?11 AND (SELECT COUNT(*) FROM aura_offer_quotes) < ?12
  ON CONFLICT(approval_id) DO NOTHING
`;

const findQuote = `SELECT ${quoteColumns} FROM aura_offer_quotes WHERE approval_id = ?1`;

function json(body, status = 200, extraHeaders) {
  return Response.json(body, {
    status,
    headers: { 'Cache-Control': 'no-store', 'X-Content-Type-Options': 'nosniff', ...extraHeaders },
  });
}

const error = (status, message, headers) => json({ error: message }, status, headers);
const object = value => value !== null && typeof value === 'object' && !Array.isArray(value);
const hexDigest = value => typeof value === 'string' && /^[0-9a-f]{64}$/.test(value);
const stake = value => typeof value === 'string' && /^[1-9][0-9]{0,19}$/.test(value);

function checkVerified(value) {
  const { eventId, eventTermsSha256, yesStake, noStake, maker, approvalId, closesAt } = value ?? {};
  const closesAtMs = typeof closesAt === 'string' ? Date.parse(closesAt) : NaN;
  if (typeof eventId !== 'string' || !/^[a-z0-9][a-z0-9-]{0,95}$/.test(eventId) ||
      !hexDigest(eventTermsSha256) || !hexDigest(approvalId) ||
      typeof maker !== 'string' || !/^[1-9A-HJ-NP-Za-km-z]{32,44}$/.test(maker) ||
      !stake(yesStake) || !stake(noStake) || BigInt(yesStake) + BigInt(noStake) > u64Max ||
      !Number.isSafeInteger(closesAtMs)) {
    throw new Error('Invalid verified offer.');
  }
  return { eventId, eventTermsSha256, yesStake, noStake, maker, approvalId, closesAtMs };
}

async function makerKey(maker) {
  const bytes = new TextEncoder().encode('foundra-aura/offer-quotes/maker/v1\n' + maker);
  const digest = new Uint8Array(await globalThis.crypto.subtle.digest('SHA-256', bytes));
  return Array.from(digest, byte => byte.toString(16).padStart(2, '0')).join('');
}

function clock(now) {
  const time = now();
  if (!Number.isSafeInteger(time) || time < 0 || time > 8_640_000_000_000_000 - displayMs) {
    throw new Error('Invalid server clock.');
  }
  return time;
}

function publicQuote(row) {
  return {
    eventId: row.eventId, eventTermsSha256: row.eventTermsSha256, yesStake: row.yesStake, noStake: row.noStake,
    observedAt: new Date(row.observedAtMs).toISOString(), expiresAt: new Date(row.expiresAtMs).toISOString(),
  };
}

export function createOfferQuotesRoute({ db, verifyOffer, now = Date.now }) {
  return async function offerQuotes(request) {
    const url = new URL(request.url);
    if (url.pathname !== offerQuotesPath) return error(404, 'Not found.');
    if (url.search || url.href.endsWith('?')) return error(400, 'Use the offer quotes endpoint without a query.');
    if (request.method === 'GET') {
      try {
        const result = await db.prepare(activeQuotes).bind(clock(now), feedLimit).all();
        if (result.success !== true || !Array.isArray(result.results)) throw new Error('Offer feed read failed.');
        const time = clock(now);
        const quotes = result.results.filter(row => row.expiresAtMs > time).map(publicQuote);
        return json({ format, network, status: 'fresh', quotes });
      } catch {
        return json({ format, network, status: 'unavailable', quotes: [] }, 503);
      }
    }
    if (request.method !== 'POST') return error(405, 'Use GET or POST.', { Allow: 'GET, POST' });
    if (request.headers.get('Origin') !== url.origin) return error(403, 'Use the Aura market desk to publish.');
    if (request.headers.get('Content-Type')?.split(';', 1)[0].trim().toLowerCase() !== 'application/json') {
      return error(415, 'Use a JSON offer request.');
    }
    if (!db || typeof db.prepare !== 'function' || typeof db.batch !== 'function' || typeof verifyOffer !== 'function') {
      return error(503, 'Offer publication is unavailable.');
    }

    let payload;
    try {
      const bytes = await readUpcomingBytes(request, bodyLimit);
      payload = JSON.parse(new TextDecoder('utf-8', { fatal: true }).decode(bytes));
      if (!object(payload) || Object.keys(payload).length !== 2 ||
          !object(payload.invite) || !object(payload.approval)) throw new Error('Invalid envelope.');
    } catch {
      return error(400, 'Invalid or oversized offer request.');
    }

    let offer;
    try {
      offer = checkVerified(await verifyOffer(payload.invite, payload.approval));
    } catch {
      return error(422, 'The signed offer could not be verified for publication.');
    }

    try {
      const { eventId, eventTermsSha256, yesStake, noStake, approvalId, closesAtMs } = offer;
      const key = await makerKey(offer.maker);
      const observedAt = clock(now);
      const expiresAt = Math.min(observedAt + displayMs, closesAtMs);
      if (expiresAt <= observedAt) return error(409, 'This approval can no longer be published.');
      const [pruned, inserted, lookup] = await db.batch([
        db.prepare(pruneClosed).bind(observedAt, cleanupLimit),
        db.prepare(insertQuote).bind(approvalId, eventId, eventTermsSha256, yesStake, noStake, key,
          observedAt, expiresAt, closesAtMs, observedAt - makerWindowMs, makerLimit, rowLimit),
        db.prepare(findQuote).bind(approvalId),
      ]);
      if ([pruned, inserted, lookup].some(result => result?.success !== true) || !Array.isArray(lookup.results)) {
        throw new Error('Offer publication failed.');
      }
      const row = lookup.results[0];
      if (!row) return error(429, 'Offer publication is at its current limit. Try again later.');
      if (row.eventId !== eventId || row.eventTermsSha256 !== eventTermsSha256 ||
          row.yesStake !== yesStake || row.noStake !== noStake || row.expiresAtMs <= clock(now)) {
        return error(409, 'This approval can no longer be published.');
      }
      return json({ status: 'published', quote: publicQuote(row) }, inserted.meta.changes === 1 ? 201 : 200);
    } catch {
      return error(503, 'Offer publication is unavailable.');
    }
  };
}
