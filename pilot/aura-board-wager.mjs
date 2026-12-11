import { findUpcomingEvent } from './aura-upcoming-events.mjs';
import { replayUpcomingEvidence, upcomingEvidenceLimit, upcomingTerms, upcomingTermsSha256 } from './aura-upcoming-evidence.mjs';

const format = 'foundra-aura/board-wager/v1';
const minimumLeadMs = 10 * 60_000;
const acceptanceSlots = 750n;
const reportGraceMs = 60n * 60_000n;
const maxSlot = (1n << 64n) - 1n;
const encoder = new TextEncoder();
const boardWagerEvidenceLimit = 4 * Math.ceil(upcomingEvidenceLimit / 3) + 32_768;

export function getBoardWagerEvent(id) {
  return findUpcomingEvent(id);
}

function lockedEvent(event) {
  const known = getBoardWagerEvent(event?.id);
  return known && JSON.stringify(upcomingTerms(known)) === JSON.stringify(upcomingTerms(event)) ? known : null;
}

function eventWindow(event) {
  const close = Date.parse(event?.closesAt);
  const resolve = Date.parse(event?.resolvesAfter);
  const archiveThrough = Date.parse(event?.captureThrough);
  if (!Number.isSafeInteger(close) || !Number.isSafeInteger(resolve) || !Number.isSafeInteger(archiveThrough) ||
      close >= resolve || resolve > archiveThrough) return null;
  return { close, resolve, archiveThrough };
}

function openWindow(window, now) {
  return window !== null && Number.isSafeInteger(now) && now <= window.close - minimumLeadMs;
}

export function boardEventOpen(event, now = Date.now()) {
  return openWindow(eventWindow(lockedEvent(event)), now);
}

function serializeTerms(event, termsSha256, publicQuote) {
  return JSON.stringify({
    format,
    event: upcomingTerms(event),
    eventTermsSha256: termsSha256,
    pricing: { version: 1, mode: 'custom' },
    ...(publicQuote && { publicQuote: true }),
  });
}

export async function makeBoardWagerTerms(event, { publicQuote = false } = {}) {
  if (typeof publicQuote !== 'boolean') throw new Error('Public quote authorization must be a boolean.');
  const known = lockedEvent(event);
  if (!known) throw new Error('The wager event does not match the public board registry.');
  return serializeTerms(known, await upcomingTermsSha256(known), publicQuote);
}

export async function readBoardWagerTerms(input) {
  if (input == null) return null;
  const isBytes = input instanceof Uint8Array;
  if (!isBytes && typeof input !== 'string') throw new Error('Expected wager terms as text or bytes.');

  let text;
  let terms;
  try {
    text = isBytes ? new TextDecoder('utf-8', { fatal: true, ignoreBOM: true }).decode(input) : input;
    terms = JSON.parse(text);
  } catch {
    text ??= new TextDecoder().decode(input);
    if (/"format"\s*:\s*"foundra-aura\/board-wager\/v1"/.test(text)) {
      throw new Error('The board wager terms are not valid canonical JSON.');
    }
    return null;
  }
  if (terms?.format !== format) return null;

  const event = getBoardWagerEvent(terms.event?.id);
  if (!event) throw new Error('The board wager event is unknown.');
  const termsSha256 = await upcomingTermsSha256(event);
  const publicQuote = terms.publicQuote === true;
  if (text !== serializeTerms(event, termsSha256, publicQuote)) {
    throw new Error('The board wager terms do not match the canonical public event and pricing terms.');
  }
  return { event, termsSha256, ...(publicQuote && { publicQuote: true }) };
}

function roundedUpSlots(milliseconds, slotMilliseconds) {
  return (milliseconds + slotMilliseconds - 1n) / slotMilliseconds;
}

/** Convert UTC schedule to planned devnet slots. Slot timing is an estimate. */
export function boardWagerDeadlines(event, slot, now = Date.now()) {
  const window = eventWindow(lockedEvent(event));
  if (!openWindow(window, now)) throw new Error('The board wager needs at least 10 minutes before picks close.');
  if (typeof slot !== 'bigint' && !Number.isSafeInteger(slot)) throw new Error('Expected a Solana slot integer.');
  const current = BigInt(slot);
  if (current < 0n || current > maxSlot) throw new Error('Solana slot is outside the u64 range.');

  const clock = BigInt(now);
  const acceptBy = current + acceptanceSlots;
  const cutoff = current + roundedUpSlots(BigInt(window.resolve) - clock, 400n);
  const reportBy = current + roundedUpSlots(BigInt(window.archiveThrough) - clock + reportGraceMs, 300n);
  if (acceptBy > cutoff || cutoff >= reportBy || reportBy > maxSlot) {
    throw new Error('Board wager deadlines are outside the valid Solana slot range.');
  }
  return { acceptBy, cutoff, reportBy };
}

export async function replayBoardWagerEvidence(board, bytes, { now = Date.now() } = {}) {
  const event = lockedEvent(board?.event);
  if (!event || board.termsSha256 !== await upcomingTermsSha256(event)) {
    throw new Error('Board wager evidence requires the locked public event terms.');
  }
  if (!Number.isSafeInteger(now) || now < Date.parse(event.resolvesAfter)) {
    throw new Error('This board wager is still waiting for its evidence window to open.');
  }
  if (!(bytes instanceof Uint8Array) || !bytes.length || bytes.length > boardWagerEvidenceLimit) {
    throw new Error('Invalid board wager archive size.');
  }
  const copy = Uint8Array.from(bytes);
  const archive = JSON.parse(new TextDecoder('utf-8', { fatal: true }).decode(copy));
  if (Date.parse(archive?.capturedAt) > now) throw new Error('The recorded capture time is in the future.');
  const { verdict, displayValue } = await replayUpcomingEvidence(event, archive);
  const digest = new Uint8Array(await globalThis.crypto.subtle.digest('SHA-256', copy));
  const evidenceSha256 = Array.from(digest, byte => byte.toString(16).padStart(2, '0')).join('');
  // The wager commits to the archive envelope. The envelope separately commits to its source bytes.
  return { verdict, displayValue, evidenceSha256 };
}
