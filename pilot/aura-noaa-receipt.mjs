import { historicalOracleExamples } from './aura-historical-oracles.mjs';
import { readUpcomingArchive, replayUpcomingEvidence, upcomingArchiveFormat, upcomingArchiveLimit } from './aura-upcoming-evidence.mjs';
import { findUpcomingEvent } from './aura-upcoming-events.mjs';

export const historicalNoaaReceiptId = 'sandy-battery-water-level';
export const noaaReceiptLimit = upcomingArchiveLimit;

const historicalFormat = 'foundra-aura/historical-noaa-receipt/v1';
const historicalTermsFormat = 'foundra-aura/historical-noaa-terms/v1';
const historicalCaptureLimit = 1024;
const historicalExample = historicalOracleExamples.find(example => example.id === historicalNoaaReceiptId);
const historicalFields = ['format', 'terms', 'termsSha256', 'evidenceSha256', 'captureBase64', 'verdict', 'displayValue'];

async function sha256(bytes) {
  const digest = await globalThis.crypto.subtle.digest('SHA-256', bytes);
  return Array.from(new Uint8Array(digest), byte => byte.toString(16).padStart(2, '0')).join('');
}

function checkExpectedHash(expected, actual, label) {
  if (expected === undefined) return;
  if (typeof expected !== 'string' || !/^[0-9a-f]{64}$/i.test(expected)) {
    throw new Error(`${label} SHA-256 must contain 64 hexadecimal characters.`);
  }
  if (expected.toLowerCase() !== actual) throw new Error(`${label} SHA-256 does not match.`);
}

function noaaEvent(id) {
  const event = findUpcomingEvent(id);
  if (!event) return null;
  const url = new URL(event.sourceUrl);
  if (event.category === 'Space weather' &&
      url.href === 'https://services.swpc.noaa.gov/products/noaa-planetary-k-index.json') return event;
  if (event.category !== 'Weather') return null;
  if (url.origin === 'https://aviationweather.gov' && url.pathname === '/api/data/metar') return event;
  if (url.origin === 'https://api.weather.gov' &&
      /^\/stations\/PANC\/observations(?:\/[^/]+)?$/.test(url.pathname)) return event;
  return null;
}

export function noaaReceiptPath(id) {
  if (id === historicalNoaaReceiptId) return '/receipts/noaa-sandy-battery-water-level.json';
  return noaaEvent(id) ? '/api/aura-upcoming-evidence?' + new URLSearchParams({ id }) : null;
}

export async function createHistoricalNoaaReceipt(rawBytes) {
  if (!(rawBytes instanceof Uint8Array) || rawBytes.byteLength === 0 || rawBytes.byteLength > historicalCaptureLimit) {
    throw new Error('Invalid historical NOAA capture size.');
  }
  const bytes = Uint8Array.from(rawBytes);
  const { id, category, title, sourceLabel, sourceUrl, observation, rule } = historicalExample;
  const terms = { format: historicalTermsFormat, id, category, title, sourceLabel, sourceUrl, observation, rule };
  const replay = await historicalExample.replay(bytes);
  return {
    format: historicalFormat,
    terms,
    termsSha256: await sha256(new TextEncoder().encode(JSON.stringify(terms))),
    evidenceSha256: replay.sha256,
    captureBase64: btoa(String.fromCharCode(...bytes)),
    verdict: replay.verdict,
    displayValue: replay.displayValue,
  };
}

async function verifyHistorical(archive) {
  if (Object.keys(archive).length !== historicalFields.length ||
      !historicalFields.every(field => Object.hasOwn(archive, field)) ||
      typeof archive.captureBase64 !== 'string' ||
      archive.captureBase64.length > 4 * Math.ceil(historicalCaptureLimit / 3)) {
    throw new Error('Invalid historical NOAA receipt.');
  }
  const bytes = Uint8Array.from(atob(archive.captureBase64), character => character.charCodeAt(0));
  const actual = await createHistoricalNoaaReceipt(bytes);
  if (JSON.stringify(archive.terms) !== JSON.stringify(actual.terms) || archive.termsSha256 !== actual.termsSha256) {
    throw new Error('The historical receipt terms do not match the replay rule.');
  }
  if (archive.evidenceSha256 !== actual.evidenceSha256 || archive.captureBase64 !== actual.captureBase64 ||
      archive.verdict !== actual.verdict || archive.displayValue !== actual.displayValue) {
    throw new Error('Historical NOAA receipt does not match the replay.');
  }
  const { id, title, rule, sourceLabel, sourceUrl, observation } = actual.terms;
  return {
    kind: 'historical', id, title, rule, sourceLabel, sourceUrl, observation,
    termsSha256: actual.termsSha256, evidenceSha256: actual.evidenceSha256,
    verdict: actual.verdict, displayValue: actual.displayValue,
  };
}

async function verifyForward(archive) {
  const event = noaaEvent(archive.terms?.id);
  if (!event) throw new Error('This receipt is not for a supported forward NOAA pick.');
  const replay = await replayUpcomingEvidence(event, archive);
  const { id, question, rule, sourceLabel, sourceUrl, closesAt } = event;
  return {
    kind: 'forward', id, title: question, rule, sourceLabel, sourceUrl, closesAt,
    capturedAt: replay.capturedAt, termsSha256: archive.termsSha256, evidenceSha256: replay.evidenceSha256,
    verdict: replay.verdict, displayValue: replay.displayValue,
  };
}

export async function verifyNoaaReceipt(receiptBytes, { expectedSha256, expectedTermsSha256 } = {}) {
  if (!(receiptBytes instanceof Uint8Array) || receiptBytes.byteLength === 0 || receiptBytes.byteLength > noaaReceiptLimit) {
    throw new Error('Invalid NOAA receipt size.');
  }
  const bytes = Uint8Array.from(receiptBytes);
  const receiptSha256 = await sha256(bytes);
  checkExpectedHash(expectedSha256, receiptSha256, 'Receipt');
  const archive = JSON.parse(new TextDecoder('utf-8', { fatal: true }).decode(bytes));
  let verified;
  if (archive?.format === historicalFormat) {
    verified = await verifyHistorical(archive);
  } else if (archive?.format === upcomingArchiveFormat) {
    verified = await verifyForward(readUpcomingArchive(bytes));
  } else {
    throw new Error('Unsupported NOAA receipt format.');
  }
  checkExpectedHash(expectedTermsSha256, verified.termsSha256, 'Terms');
  return { ...verified, receiptSha256 };
}
