import { readBlsCpiArchive, sha256Hex } from './official-bls-cpi.mjs';

export const cpiPickRule = Object.freeze({
  id: 'us-cpi-november-2026',
  sourceId: 'bls-cpi',
  recordId: '2026-11',
  releaseDate: '2026-12-10',
  closesAt: '2026-12-10T13:25:00Z',
  scheduledAt: '2026-12-10T13:30:00Z',
  captureThrough: '2026-12-10T16:00:00Z',
  publisherEmbargoEt: '8:30 a.m. (ET)',
  thresholdTenths: 30,
  comparison: 'gte',
  unit: 'tenths-percent',
  missingOutcome: 'unresolved',
  metric: 'CPI-U, U.S. city average, all items, unadjusted 12-month percent change in Table 1',
  sourceUrl: 'https://www.bls.gov/news.release/archives/cpi_12102026.htm',
});

export const cpiPickArchiveLimit = 4 * 1024 * 1024;
const schemaVersion = 1;
const contentType = 'text/html';
const captureFile = 'source.html';
const timeKind = 'collector-clock-unattested';
const vintage = 'archive-as-observed';

// Use a recorded clock observation without claiming it independently proves publication time.
export function validateCpiPickCaptureTime(observedAt) {
  if (typeof observedAt !== 'string' || !/^\d{4}-\d{2}-\d{2}T\d{2}:\d{2}:\d{2}(?:\.\d{3})?Z$/.test(observedAt)) {
    throw new Error('Use an ISO UTC timestamp for the CPI capture observation.');
  }
  const instant = Date.parse(observedAt);
  const full = observedAt.length === 20 ? observedAt.replace(/Z$/, '.000Z') : observedAt;
  if (!Number.isFinite(instant) || new Date(instant).toISOString() !== full) {
    throw new Error('Use an ISO UTC timestamp for the CPI capture observation.');
  }
  if (instant < Date.parse(cpiPickRule.scheduledAt) || instant > Date.parse(cpiPickRule.captureThrough)) {
    throw new Error('The CPI capture observation is outside the published window.');
  }
  return full;
}

function copyArchive(input) {
  const bytes = input instanceof ArrayBuffer ? new Uint8Array(input) : input;
  if (!(bytes instanceof Uint8Array) || bytes.byteLength === 0 || bytes.byteLength > cpiPickArchiveLimit) {
    throw new Error('Provide the original, bounded CPI archive bytes.');
  }
  return Uint8Array.from(bytes);
}

function readEdition(bytes, releaseId) {
  const html = new TextDecoder('utf-8', { fatal: true }).decode(bytes);
  const edition = readBlsCpiArchive(html, { ...cpiPickRule, releaseId });
  if (edition.publisherEmbargoEt !== cpiPickRule.publisherEmbargoEt) {
    throw new Error('The BLS publisher embargo time differs from the scheduled edition.');
  }
  return edition;
}

export async function createCpiPickManifest(rawBytes, observedAt) {
  const timestamp = validateCpiPickCaptureTime(observedAt);
  const bytes = copyArchive(rawBytes);
  const edition = readEdition(bytes);
  return {
    schemaVersion,
    pickId: cpiPickRule.id,
    sourceId: cpiPickRule.sourceId,
    recordId: cpiPickRule.recordId,
    releaseDate: cpiPickRule.releaseDate,
    releaseId: edition.releaseId,
    sourceUrl: cpiPickRule.sourceUrl,
    rule: cpiPickRule,
    publisher: { publisherEmbargoEt: edition.publisherEmbargoEt, vintage },
    observation: {
      observedAt: timestamp,
      timeKind,
      contentType,
      byteLength: bytes.byteLength,
      sha256: await sha256Hex(bytes),
      file: captureFile,
    },
  };
}

function matchesRule(rule) {
  const fields = Object.entries(cpiPickRule);
  return fields.every(([field, value]) => rule?.[field] === value) && Object.keys(rule).length === fields.length;
}

export async function replayCpiPick(rawBytes, manifest) {
  const observation = manifest?.observation;
  if (manifest?.schemaVersion !== schemaVersion || manifest.pickId !== cpiPickRule.id ||
      manifest.sourceId !== cpiPickRule.sourceId || manifest.recordId !== cpiPickRule.recordId ||
      manifest.releaseDate !== cpiPickRule.releaseDate || manifest.sourceUrl !== cpiPickRule.sourceUrl ||
      !/^USDL-26-\d{4}$/.test(manifest.releaseId) || manifest.publisher?.vintage !== vintage ||
      !matchesRule(manifest.rule) ||
      observation?.timeKind !== timeKind || observation.contentType !== contentType ||
      observation.file !== captureFile || !/^[a-f0-9]{64}$/.test(observation.sha256)) {
    throw new Error('The CPI manifest does not match this pick and source edition.');
  }
  const observedAt = validateCpiPickCaptureTime(observation.observedAt);
  const bytes = copyArchive(rawBytes);
  const sha256 = await sha256Hex(bytes);
  if (observation.byteLength !== bytes.byteLength || observation.sha256 !== sha256) {
    throw new Error('The CPI archive does not match the recorded byte length and SHA-256.');
  }
  const edition = readEdition(bytes, manifest.releaseId);
  if (manifest.publisher.publisherEmbargoEt !== edition.publisherEmbargoEt) {
    throw new Error('The manifest does not match the BLS publisher release header.');
  }
  const { releaseId, observedValue, displayValue } = edition;
  const outcome = observedValue === null ? cpiPickRule.missingOutcome : observedValue >= cpiPickRule.thresholdTenths ? 'yes' : 'no';
  return {
    sourceId: cpiPickRule.sourceId,
    recordId: cpiPickRule.recordId,
    releaseId,
    outcome,
    observedValue,
    displayValue,
    sha256,
    observedAt,
  };
}
