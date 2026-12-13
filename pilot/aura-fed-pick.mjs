import { sha256Hex } from './official-bls-cpi.mjs';

export const fedPickRule = Object.freeze({
  id: 'fed-cut-december-2026',
  sourceId: 'federal-reserve-fomc',
  recordId: '2026-12-09',
  releaseDate: '2026-12-09',
  releaseId: 'monetary20261209a',
  closesAt: '2026-12-09T18:45:00Z',
  scheduledAt: '2026-12-09T19:00:00Z',
  captureThrough: '2026-12-09T21:30:00Z',
  publisherReleaseTime: '2:00 p.m. EST',
  thresholdBasisPoints: 400,
  comparison: 'lt',
  unit: 'basis-points',
  metric: 'Upper bound of the federal funds target range decided by the FOMC in the December statement',
  sourceUrl: 'https://www.federalreserve.gov/newsevents/pressreleases/monetary20261209a.htm',
});

export const fedPickArchiveLimit = 1024 * 1024;
const schemaVersion = 1;
const contentType = 'text/html';
const captureFile = 'source.html';
const timeKind = 'collector-clock-unattested';
const vintage = 'statement-as-observed';
const statementTitle = 'Federal Reserve issues FOMC statement';
// The pinned edition appears with an unpadded or zero-padded day.
const publisherDate = /^December 0?9, 2026$/;
const publisherNotice = `For release at ${fedPickRule.publisherReleaseTime}`;

export function validateFedPickCaptureTime(observedAt) {
  if (typeof observedAt !== 'string' || !/^\d{4}-\d{2}-\d{2}T\d{2}:\d{2}:\d{2}(?:\.\d{3})?Z$/.test(observedAt)) {
    throw new Error('Use an ISO UTC timestamp for the FOMC capture observation.');
  }
  const instant = Date.parse(observedAt);
  const timestamp = observedAt.length === 20 ? observedAt.replace(/Z$/, '.000Z') : observedAt;
  if (!Number.isFinite(instant) || new Date(instant).toISOString() !== timestamp) {
    throw new Error('Use an ISO UTC timestamp for the FOMC capture observation.');
  }
  if (instant < Date.parse(fedPickRule.scheduledAt) || instant > Date.parse(fedPickRule.captureThrough)) {
    throw new Error('The FOMC capture observation is outside the published window.');
  }
  return timestamp;
}

function copyArchive(input) {
  const bytes = input instanceof ArrayBuffer ? new Uint8Array(input) : input;
  if (!(bytes instanceof Uint8Array) || bytes.byteLength === 0 || bytes.byteLength > fedPickArchiveLimit) {
    throw new Error('Provide the original, bounded FOMC statement bytes.');
  }
  return Uint8Array.from(bytes);
}

function one(matches, field) {
  const [first, second] = matches;
  if (!first || second) throw new Error(`Expected exactly one FOMC ${field}.`);
  return first;
}

function text(fragment) {
  return fragment.replace(/<[^>]*>/g, '')
    .replace(/&(?:nbsp|#160|#x[aA]0);/g, ' ')
    .replace(/&(?:ndash|mdash|minus|#8211|#8212|#8722);|[\u2013\u2014\u2212]/g, '-')
    .replace(/\s+/g, ' ').trim();
}

const wholePercent = String.raw`(?:0|[1-9]\d?)`;
const fraction = String.raw`[1-9]\d?\/[1-9]\d?`;
const unsignedRate = String.raw`(?:${wholePercent}(?:-${fraction}|\.\d{1,2})?|${fraction})`;
const publishedRate = String.raw`-?${unsignedRate}`;
const rangeAfterDecision = new RegExp(
  String.raw`^\s*(?:at|to|by\s+${unsignedRate}\s+percentage points?\s+to)\s+(${publishedRate})\s+to\s+(${publishedRate})\s+percent(?=[\s,.;]|$)`,
  'i',
);

function rateInBasisPoints(published) {
  const sign = published.startsWith('-') ? -1 : 1;
  const unsigned = published.replace(/^-/, '');
  const mixed = /^(?:(\d+)-)?(\d+)\/(\d+)$/.exec(unsigned);
  if (mixed) {
    const [, whole = '0', numerator, denominator] = mixed;
    const fractionalBasisPoints = Number(numerator) * 100 / Number(denominator);
    if (Number(numerator) >= Number(denominator) || !Number.isInteger(fractionalBasisPoints)) {
      throw new Error('The FOMC target bounds must be exact whole basis points.');
    }
    return sign * (Number(whole) * 100 + fractionalBasisPoints);
  }
  const [whole, decimal = ''] = unsigned.split('.');
  return sign * (Number(whole) * 100 + Number(decimal.padEnd(2, '0')));
}

function readStatement(bytes) {
  const html = new TextDecoder('utf-8', { fatal: true }).decode(bytes).trim();
  if (!/^<!doctype html>/i.test(html) || !/<\/html>$/i.test(html)) {
    throw new Error('Expected a complete FOMC statement HTML document.');
  }

  // The Fed's historical template uses a statement article, a separate Last Update footer,
  // and a release-time paragraph that the next tag can close implicitly.
  const markup = html.replace(/<!--[\s\S]*?-->|<(script|style|template|noscript)\b[^>]*>[\s\S]*?<\/\1\s*>/gi, '');
  const [, head] = one(markup.matchAll(/<head\b[^>]*>([\s\S]*?)<\/head>/gi), 'document head');
  const [, title] = one(head.matchAll(/<title\b[^>]*>([^<]*)<\/title>/gi), 'document title');
  const [urlTag] = one(Array.from(head.matchAll(/<meta\b[^>]*>/gi))
    .filter(([tag]) => /\sproperty="og:url"/i.test(tag)), 'publisher URL');
  if (text(title) !== `Federal Reserve Board - ${statementTitle}` ||
      /\scontent="([^"]*)"/i.exec(urlTag)?.[1] !== fedPickRule.sourceUrl) {
    throw new Error('The FOMC statement title or publisher URL differs from the pinned edition.');
  }

  const start = one(markup.matchAll(/<div\s+id="article"\s*>/gi), 'statement article');
  const footer = one(markup.matchAll(/<div\s+id="lastUpdate"\s+class="lastUpdate"\s*>/gi), 'statement footer');
  if (footer.index <= start.index) throw new Error('The FOMC statement article is incomplete.');
  const article = markup.slice(start.index + start[0].length, footer.index);
  const [, heading] = one(article.matchAll(/<h3\s+class="title"\s*>\s*([^<]*)<\/h3>/gi), 'statement heading');
  const [, date] = one(article.matchAll(/<p\s+class="article__time"\s*>\s*([^<]*)<\/p>/gi), 'statement date');
  const [, notice] = one(article.matchAll(/<p\s+class="releaseTime"\s*>([^<]*)/gi), 'statement release time');
  if (text(heading) !== statementTitle || !publisherDate.test(text(date)) || text(notice) !== publisherNotice) {
    throw new Error('The FOMC statement heading, release date, or release time differs from the pinned edition.');
  }

  const decisions = Array.from(article.matchAll(/<p\b[^>]*>([\s\S]*?)(?=<\/?p\b|$)/gi))
    .flatMap(([, paragraph]) => {
      const normalized = text(paragraph);
      return Array.from(normalized.matchAll(/\bthe Committee (?:decided|voted) to (?:maintain|lower|raise|increase|reduce|decrease|set) the target range for the federal funds rate\b/gi),
        decision => normalized.slice(decision.index + decision[0].length));
    });
  const range = rangeAfterDecision.exec(one(decisions, 'Committee target-range decision'));
  if (!range) throw new Error('The FOMC Committee decision does not state a supported target range.');
  const lowerBasisPoints = rateInBasisPoints(range[1]);
  const upperBasisPoints = rateInBasisPoints(range[2]);
  if (lowerBasisPoints >= upperBasisPoints) throw new Error('The FOMC target range bounds are invalid.');
  return { lowerBasisPoints, upperBasisPoints };
}

export async function createFedPickManifest(rawBytes, observedAt) {
  const timestamp = validateFedPickCaptureTime(observedAt);
  const bytes = copyArchive(rawBytes);
  readStatement(bytes);
  return {
    schemaVersion,
    pickId: fedPickRule.id,
    sourceId: fedPickRule.sourceId,
    recordId: fedPickRule.recordId,
    releaseDate: fedPickRule.releaseDate,
    releaseId: fedPickRule.releaseId,
    sourceUrl: fedPickRule.sourceUrl,
    rule: fedPickRule,
    publisher: { title: statementTitle, releaseTime: fedPickRule.publisherReleaseTime, vintage },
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
  const fields = Object.entries(fedPickRule);
  return fields.every(([field, value]) => rule?.[field] === value) && Object.keys(rule).length === fields.length;
}

export async function replayFedPick(rawBytes, manifest) {
  const observation = manifest?.observation;
  if (manifest?.schemaVersion !== schemaVersion || manifest.pickId !== fedPickRule.id ||
      manifest.sourceId !== fedPickRule.sourceId || manifest.recordId !== fedPickRule.recordId ||
      manifest.releaseDate !== fedPickRule.releaseDate || manifest.releaseId !== fedPickRule.releaseId ||
      manifest.sourceUrl !== fedPickRule.sourceUrl || !matchesRule(manifest.rule) ||
      manifest.publisher?.title !== statementTitle || manifest.publisher.releaseTime !== fedPickRule.publisherReleaseTime ||
      manifest.publisher.vintage !== vintage || observation?.timeKind !== timeKind ||
      observation.contentType !== contentType || observation.file !== captureFile ||
      typeof observation.sha256 !== 'string' || !/^[a-f0-9]{64}$/.test(observation.sha256)) {
    throw new Error('The FOMC manifest does not match this pick and source edition.');
  }
  const observedAt = validateFedPickCaptureTime(observation.observedAt);
  const bytes = copyArchive(rawBytes);
  const sha256 = await sha256Hex(bytes);
  if (observation.byteLength !== bytes.byteLength || observation.sha256 !== sha256) {
    throw new Error('The FOMC statement does not match the recorded byte length and SHA-256.');
  }
  const { lowerBasisPoints, upperBasisPoints } = readStatement(bytes);
  return {
    sourceId: fedPickRule.sourceId,
    recordId: fedPickRule.recordId,
    releaseId: fedPickRule.releaseId,
    outcome: upperBasisPoints < fedPickRule.thresholdBasisPoints ? 'yes' : 'no',
    observedValue: upperBasisPoints,
    lowerBasisPoints,
    upperBasisPoints,
    displayValue: `${(upperBasisPoints / 100).toFixed(2)}%`,
    sha256,
    observedAt,
  };
}
