import { readUpcomingBytes } from './aura-upcoming-evidence.mjs';
import { americanOdds } from './aura-moneyline.js';

const endpoint = '/api/aura-offer-quotes';
const pollMs = 30_000;
const maximumDisplayMs = 60_000;
const responseLimit = 96 * 1024;
const maxRows = 240;
const maxStake = (1n << 64n) - 1n;
const subscribers = new Set();
let state = 'loading';
let cachedQuotes = new Map();
let refreshAfter = 0;
let pending = false;
let expiryTimer;

function canonicalTime(value) {
  if (typeof value !== 'string' || !/^\d{4}-\d\d-\d\dT\d\d:\d\d:\d\d(?:\.\d{3})?Z$/.test(value)) return NaN;
  const milliseconds = Date.parse(value);
  const canonical = value.length === 20 ? value.slice(0, -1) + '.000Z' : value;
  return Number.isFinite(milliseconds) && new Date(milliseconds).toISOString() === canonical
    ? milliseconds : NaN;
}

function decodeQuote(row, now) {
  if (typeof row?.eventId !== 'string' || !/^[a-z0-9-]{1,100}$/.test(row.eventId) ||
      typeof row.eventTermsSha256 !== 'string' || !/^[a-f0-9]{64}$/.test(row.eventTermsSha256) ||
      typeof row.yesStake !== 'string' || typeof row.noStake !== 'string' ||
      !/^[1-9]\d{0,19}$/.test(row.yesStake) || !/^[1-9]\d{0,19}$/.test(row.noStake)) return null;
  const yesStake = BigInt(row.yesStake);
  const noStake = BigInt(row.noStake);
  const observedAt = canonicalTime(row.observedAt);
  const expiresAt = canonicalTime(row.expiresAt);
  if (yesStake + noStake > maxStake || !(observedAt <= now && expiresAt > now &&
    expiresAt - observedAt <= maximumDisplayMs)) return null;
  return { eventId: row.eventId, yesStake, noStake, eventTermsSha256: row.eventTermsSha256, observedAt, expiresAt };
}

function decodeQuotes(payload, now) {
  if (payload?.format !== 'foundra-aura/offer-quotes/v1' || payload.network !== 'solana:devnet' ||
      payload.status !== 'fresh' || !Array.isArray(payload.quotes) || payload.quotes.length > maxRows) {
    throw new Error('Unexpected offer quote feed.');
  }
  const quotes = new Map();
  for (const row of payload.quotes) {
    const quote = decodeQuote(row, now);
    if (!quote) continue;
    const previous = quotes.get(quote.eventId);
    if (!previous || quote.observedAt > previous.observedAt) quotes.set(quote.eventId, quote);
  }
  return quotes;
}

export function currentOfferQuote(eventId, termsSha256) {
  const quote = cachedQuotes.get(eventId);
  if (state !== 'fresh') return { status: state };
  if (quote && quote.eventTermsSha256 === termsSha256 && quote.expiresAt > Date.now()) return { status: 'fresh', quote };
  return { status: 'none' };
}

export const quoteMoneyline = ({ yesStake, noStake }) =>
  'Yes ' + americanOdds(yesStake, noStake) + ' / No ' + americanOdds(noStake, yesStake);

function publishState() {
  clearTimeout(expiryTimer);
  if (document.hidden) return;
  for (const { render, visible } of subscribers) if (visible()) render();
  const now = Date.now();
  const nextExpiry = Math.min(...[...cachedQuotes.values()].filter(quote => quote.expiresAt > now).map(quote => quote.expiresAt));
  if (nextExpiry !== Infinity) expiryTimer = setTimeout(publishState, Math.min(pollMs, nextExpiry - now));
}

async function poll() {
  if (document.hidden || ![...subscribers].some(subscriber => subscriber.visible())) return;
  if (pending || Date.now() < refreshAfter) {
    publishState();
    return;
  }
  pending = true;
  refreshAfter = Date.now() + pollMs;
  try {
    const response = await fetch(endpoint, { credentials: 'omit', redirect: 'error', signal: AbortSignal.timeout(7_500) });
    if (!response.ok) throw new Error('Offer quote feed unavailable.');
    const bytes = await readUpcomingBytes(response, responseLimit);
    cachedQuotes = decodeQuotes(JSON.parse(new TextDecoder('utf-8', { fatal: true }).decode(bytes)), Date.now());
    state = 'fresh';
  } catch {
    state = 'unavailable';
    cachedQuotes = new Map();
  } finally {
    pending = false;
    publishState();
  }
}

export function watchOfferQuotes(render, visible) {
  subscribers.add({ render, visible });
  if (subscribers.size === 1) {
    window.setInterval(poll, pollMs);
    window.addEventListener('hashchange', poll);
    document.addEventListener('visibilitychange', poll);
  }
  void poll();
}

export async function publishOfferQuote(invite, approval) {
  const response = await fetch(endpoint, { method: 'POST', credentials: 'omit', redirect: 'error',
    headers: { 'Content-Type': 'application/json' }, signal: AbortSignal.timeout(8_000),
    body: JSON.stringify({ invite, approval }) });
  if (![200, 201].includes(response.status)) return false;
  const bytes = await readUpcomingBytes(response, 4096);
  const result = JSON.parse(new TextDecoder('utf-8', { fatal: true }).decode(bytes));
  const quote = decodeQuote(result?.quote, Date.now());
  const terms = JSON.parse(invite.termsDocument);
  return Boolean(result?.status === 'published' && quote && quote.eventId === terms.event?.id &&
    quote.eventTermsSha256 === terms.eventTermsSha256 && String(quote.yesStake) === invite.yesStake &&
    String(quote.noStake) === invite.noStake);
}
