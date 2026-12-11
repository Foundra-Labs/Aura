const dayMs = 24 * 60 * 60 * 1000;
const captureDays = 3;
const sourceLabel = 'NOAA Space Weather Prediction Center · Estimated Planetary Kp';
const sourceUrl = 'https://services.swpc.noaa.gov/products/noaa-planetary-k-index.json';
const sourceProductUrl = 'https://www.spaceweather.gov/products/planetary-k-index';
const sourceChartCodeUrl = 'https://www.spaceweather.gov/modules/custom/swpc_planetary_k_index/planetary_k_index.js';
const sourceTermsUrl = 'https://www.weather.gov/disclaimer';
const utcBinHours = Object.freeze(['00', '03', '06', '09', '12', '15', '18', '21']);
const binTagPattern = /^\d{4}-\d{2}-\d{2}T(?:00|03|06|09|12|15|18|21):00:00$/u;
const thresholdKp = 5;
const archiveRowLimit = 96;
const archiveByteLimit = 32 * 1024;

function utcDay(value) {
  const day = Date.parse(value + 'T00:00:00Z');
  if (!Number.isFinite(day) || new Date(day).toISOString().slice(0, 10) !== value) {
    throw new Error('Invalid UTC calendar day.');
  }
  return day;
}

function utcTimestamp(time) {
  return new Date(time).toISOString().replace('.000Z', 'Z');
}

function replayKpDay(bytes, rule) {
  if (!(bytes instanceof Uint8Array) || !bytes.byteLength || bytes.byteLength > rule.archiveByteLimit) {
    throw new Error('Invalid NOAA planetary Kp capture byte length.');
  }
  const rows = JSON.parse(new TextDecoder('utf-8', { fatal: true }).decode(bytes));
  if (!Array.isArray(rows) || rows.length > rule.archiveRowLimit) {
    throw new Error('Expected a bounded NOAA estimated planetary Kp observation array.');
  }

  const required = new Set(rule.requiredTimeTags);
  const seen = new Set();
  let peakKp = 0;
  for (const row of rows) {
    const tag = row?.time_tag;
    if (typeof tag !== 'string' || !binTagPattern.test(tag) ||
        typeof row.Kp !== 'number' || !Number.isFinite(row.Kp) || row.Kp < 0 || row.Kp > 9) {
      throw new Error('Malformed NOAA estimated planetary Kp observation.');
    }
    utcDay(tag.slice(0, 10));
    if (seen.has(tag)) throw new Error('Duplicate NOAA estimated planetary Kp observation.');
    seen.add(tag);
    if (required.delete(tag)) peakKp = Math.max(peakKp, row.Kp);
  }

  if (required.size !== 0) return null;
  return {
    verdict: peakKp >= rule.thresholdKp ? 'yes' : 'no',
    displayValue: `NOAA reported estimated Kp up to ${peakKp} (8 of 8 UTC bins)`,
  };
}

/** Resolve a Space weather candidate ID to the same rule before or after collection. */
export function spaceEventForDate(date) {
  if (typeof date !== 'string' || !/^\d{4}-\d{2}-\d{2}$/u.test(date) || date > '9999-12-27') {
    throw new Error('Provide a valid UTC date and collection window in YYYY-MM-DD form.');
  }
  const day = utcDay(date);
  const closesAt = utcTimestamp(day);
  const resolvesAfter = utcTimestamp(day + dayMs);
  const captureThrough = utcTimestamp(day + (1 + captureDays) * dayMs);
  const requiredTimeTags = Object.freeze(utcBinHours.map(hour => `${date}T${hour}:00:00`));
  const ruleData = Object.freeze({
    parserVersion: 'noaa-swpc-planetary-kp-day-v1',
    sourceUrl,
    sourceProductUrl,
    sourceChartCodeUrl,
    sourceTermsUrl,
    sourceProduct: 'NOAA SWPC estimated 3-hour planetary Kp observations',
    sourceTimeConvention: 'time_tag marks the start of a three-hour UTC bin and has no timezone suffix',
    date,
    closesAt,
    resolvesAfter,
    captureThrough,
    requiredTimeTags,
    observationValidation: 'unique on-grid UTC time_tag and numeric Kp in 0–9 for every observation',
    thresholdKp,
    comparison: 'greater or equal',
    archiveSelection: 'first valid exact source bytes captured from resolvesAfter through captureThrough inclusive',
    archiveRowLimit,
    archiveByteLimit,
    unavailable: 'unresolved',
  });
  return {
    id: 'space-kp-' + date,
    category: 'Space weather',
    question: `Will NOAA report an estimated planetary Kp of 5 or higher in any three-hour UTC bin on ${date}?`,
    sourceLabel,
    sourceUrl,
    closesAt,
    resolvesAfter,
    captureThrough,
    rule: 'Use the first valid archive of the exact NOAA SWPC observation feed collected from the end of the ' +
      'UTC day through the next 72 hours. Require all eight three-hour UTC bins. Yes if NOAA reported an ' +
      'estimated Kp of at least 5 in any bin. No if all eight values are below 5. Missing, duplicate, or ' +
      'malformed evidence leaves the question unresolved unless a later in-window capture passes validation.',
    ruleData,
    replay: bytes => replayKpDay(bytes, ruleData),
  };
}
