// USGS Earthquake Catalog API: https://earthquake.usgs.gov/fdsnws/event/1/
const endpoint = 'https://earthquake.usgs.gov/fdsnws/event/1/query';
const parserVersion = 'usgs-weekly-magnitude-geojson-v1';
const day = 24 * 60 * 60 * 1000;
const reviewDelayDays = 3;
const collectionDays = 7;
const threshold = 6;
const limit = 20_000;
const offset = 1;
const maxBytes = 2 * 1024 * 1024;

function mondayTime(date) {
  if (typeof date !== 'string' || date.length !== 10 || !/^\d{4}-\d{2}-\d{2}$/u.test(date)) {
    throw new Error('Expected a UTC Monday in YYYY-MM-DD form.');
  }
  const monday = new Date(`${date}T00:00:00.000Z`);
  if (monday.getUTCDay() !== 1 || monday.toISOString().slice(0, 10) !== date) {
    throw new Error('Expected a valid UTC Monday.');
  }
  return monday.getTime();
}

const iso = time => new Date(time).toISOString();

function matchesQuery(value, lockedUrl) {
  if (typeof value !== 'string') return false;
  let observed;
  try {
    observed = new URL(value);
  } catch {
    return false;
  }
  const expected = new URL(lockedUrl);
  return observed.origin === expected.origin && observed.pathname === expected.pathname &&
    !observed.username && !observed.password && !observed.hash &&
    observed.searchParams.size === expected.searchParams.size &&
    Array.from(expected.searchParams).every(([key, entry]) => observed.searchParams.get(key) === entry);
}

function replayCatalog(bytes, { sourceUrl, weekStart, weekEnd, firstCapture, lastCapture }, capturedAt) {
  if (!(bytes instanceof Uint8Array) || bytes.byteLength === 0 || bytes.byteLength > maxBytes) {
    throw new Error('Invalid USGS capture length.');
  }
  const catalog = JSON.parse(new TextDecoder('utf-8', { fatal: true }).decode(bytes));
  const metadata = catalog?.metadata;
  const features = catalog?.features;
  if (catalog?.type !== 'FeatureCollection' || !Array.isArray(features) ||
      metadata?.status !== 200 || metadata.limit !== limit || metadata.offset !== offset ||
      !Number.isSafeInteger(metadata.generated) || !matchesQuery(metadata.url, sourceUrl) ||
      features.length >= limit ||
      (Object.hasOwn(metadata, 'count') && metadata.count !== features.length)) {
    throw new Error('Expected a complete USGS catalog response for the locked weekly query.');
  }
  if (metadata.generated < firstCapture || metadata.generated > Math.min(lastCapture, capturedAt)) return null;

  const ids = new Set();
  let previousTime = weekStart;
  let reviewed = true;
  for (const feature of features) {
    const properties = feature?.properties;
    if (feature?.type !== 'Feature' || typeof feature.id !== 'string' || !feature.id ||
        /[^A-Za-z0-9_-]/u.test(feature.id) || ids.has(feature.id) ||
        properties?.type !== 'earthquake' || !Number.isFinite(properties.mag) ||
        properties.mag < threshold || !Number.isSafeInteger(properties.time) ||
        properties.time < previousTime || properties.time >= weekEnd ||
        !Number.isSafeInteger(properties.updated) || properties.updated < properties.time ||
        properties.updated > metadata.generated ||
        !['reviewed', 'automatic'].includes(properties.status)) {
      throw new Error('Invalid or ambiguous USGS event in the weekly response.');
    }
    ids.add(feature.id);
    previousTime = properties.time;
    if (properties.status === 'automatic') reviewed = false;
  }
  if (!reviewed) return null;

  const count = features.length;
  return {
    verdict: count > 0 ? 'yes' : 'no',
    displayValue: `${count} reviewed M6.0+ ${count === 1 ? 'earthquake' : 'earthquakes'}`,
  };
}

export function usgsEventForDate(date) {
  const weekStart = mondayTime(date);
  const weekEnd = weekStart + 7 * day;
  const firstCapture = weekEnd + reviewDelayDays * day;
  const lastCapture = firstCapture + collectionDays * day;
  const closesAt = iso(weekStart);
  const resolvesAfter = iso(firstCapture);
  const captureThrough = iso(lastCapture);
  if (captureThrough.length !== 24) throw new Error('The UTC week exceeds the supported date range.');

  // FDSN bounds are inclusive and GeoJSON origin times are Unix milliseconds.
  const query = {
    format: 'geojson',
    starttime: closesAt,
    endtime: iso(weekEnd - 1),
    minmagnitude: String(threshold),
    eventtype: 'earthquake',
    orderby: 'time-asc',
    limit: String(limit),
    offset: String(offset),
  };
  // Keep all review states so an automatic candidate cannot disappear into an empty result.
  const sourceUrl = `${endpoint}?${new URLSearchParams(query)}`;
  return {
    id: `usgs-weekly-${date}`,
    category: 'Earth science',
    question: `Will the USGS catalog record at least one M6.0+ earthquake worldwide in the UTC week starting ${date}?`,
    sourceLabel: 'U.S. Geological Survey · Earthquake Catalog',
    sourceUrl,
    closesAt,
    resolvesAfter,
    captureThrough,
    rule: 'Use earthquake origin times from Monday 00:00 UTC through the final millisecond before the next Monday. ' +
      'Wait 72 hours after the week ends and use the first valid archived, complete USGS catalog response. ' +
      'One or more reviewed earthquakes of magnitude 6.0 or greater resolves Yes. ' +
      'A complete empty response resolves No. Unreviewed candidates, unavailable or ambiguous evidence stay unresolved.',
    ruleData: {
      parserVersion,
      provider: 'USGS Earthquake Catalog FDSN GeoJSON',
      sourceUrl,
      query,
      geography: 'worldwide',
      weekStartsAt: closesAt,
      weekEndsBefore: iso(weekEnd),
      reviewDelayDays,
      closesAt,
      resolvesAfter,
      captureThrough,
      archiveSelection: 'first valid exact-query response generated and captured in the collection window',
      completeness: 'HTTP 200 GeoJSON with matching query, first page, and fewer than 20000 events',
      reviewSelection: 'all queried candidates must have reviewed status',
      eventTime: 'properties.time in Unix milliseconds',
      magnitude: 'preferred catalog magnitude in properties.mag, greater than or equal to 6.0',
      maxBytes,
      unavailable: 'unresolved',
    },
    replay: (bytes, { capturedAt = lastCapture } = {}) =>
      replayCatalog(bytes, { sourceUrl, weekStart, weekEnd, firstCapture, lastCapture }, capturedAt),
  };
}
