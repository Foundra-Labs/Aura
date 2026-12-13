const dayMs = 24 * 60 * 60 * 1000;
const minLeadDays = 1;
const horizonDays = 7;
const station = 'PANC';
const stationUrl = 'https://api.weather.gov/stations/PANC';
const observationsUrl = stationUrl + '/observations';
const sourceLabel = 'NOAA National Weather Service · PANC airport METAR';
const sourceTermsUrl = 'https://www.weather.gov/disclaimer';
const parserVersion = 'nws-panc-window-metar-tenths-v1';
const thresholdTenthsCelsius = -50;
const archiveRowLimit = 16;
const archiveByteLimit = 256 * 1024;
const remarksGroupPattern = /^T([01])([0-9]{3})(?:[01][0-9]{3}|\/\/\/\/)?$/;

function replayObservationWindow(bytes, rule) {
  if (!(bytes instanceof Uint8Array) || !bytes.byteLength || bytes.byteLength > archiveByteLimit) {
    throw new Error('Invalid NWS observation capture byte length.');
  }
  const archive = JSON.parse(new TextDecoder('utf-8', { fatal: true }).decode(bytes));
  if (archive?.type !== 'FeatureCollection' || !Array.isArray(archive.features)) {
    throw new Error('Expected an NWS observation collection.');
  }
  // The NWS response can emit a next-page cursor even below the cap. The cursor
  // drops the date window, so it never participates in this rule.
  if (archive.features.length >= archiveRowLimit) {
    throw new Error('The observation limit prevents a complete check of this window.');
  }

  const start = rule.observationStart.slice(0, -1) + '+00:00';
  const end = rule.observationEnd.slice(0, -1) + '+00:00';
  const seen = new Set();
  let reading;
  for (const feature of archive.features) {
    const observation = feature?.properties;
    const observationTime = observation?.timestamp;
    if (feature?.type !== 'Feature' || observation?.station !== stationUrl ||
        typeof observationTime !== 'string' || !/^\d{4}-\d{2}-\d{2}T\d{2}:\d{2}:\d{2}\+00:00$/.test(observationTime) ||
        feature.id !== observationsUrl + '/' + observationTime || seen.has(feature.id)) {
      throw new Error('Invalid or duplicate PANC observation identity.');
    }
    if (observationTime < start || observationTime > end) {
      throw new Error('The PANC observation falls outside the locked UTC window.');
    }
    seen.add(feature.id);

    const raw = observation.rawMessage;
    if (raw == null || raw === '') continue;
    if (typeof raw !== 'string') throw new Error('Invalid raw PANC report.');
    const message = raw.trim().replace(/=$/, '').trimEnd();
    if (!message) continue;
    const tokens = message.split(/\s+/);
    if (tokens[0] === 'SPECI') continue;
    const header = tokens[0] === 'METAR' ? 1 : 0;
    const expectedMetarTime = observationTime.slice(8, 10) + observationTime.slice(11, 13) +
      observationTime.slice(14, 16) + 'Z';
    if (tokens[header] !== station || tokens[header + 1] !== expectedMetarTime) {
      throw new Error('The raw METAR station or time differs from its NWS record.');
    }
    if (tokens.includes('NIL')) continue;
    const remarks = tokens.indexOf('RMK', header + 2);
    if (remarks < 0) continue;
    if (tokens.indexOf('RMK', remarks + 1) !== -1) throw new Error('Ambiguous METAR remarks.');
    const candidates = tokens.slice(remarks + 1).filter(token => /^T[0-9]/.test(token));
    if (candidates.length > 1) throw new Error('Ambiguous METAR temperature groups.');
    if (candidates.length === 0) continue;
    const match = remarksGroupPattern.exec(candidates[0]);
    if (!match) throw new Error('Malformed METAR temperature group.');
    if (reading !== undefined) throw new Error('Multiple eligible METARs in the observation window.');
    reading = Number(match[2]) * (match[1] === '1' ? -1 : 1);
  }
  if (reading === undefined) return null;

  const displaySign = reading < 0 ? '−' : '';
  return {
    verdict: reading >= thresholdTenthsCelsius ? 'yes' : 'no',
    displayValue: `${displaySign}${(Math.abs(reading) / 10).toFixed(1)} °C`,
  };
}

function makeCandidate(day) {
  const date = new Date(day).toISOString().slice(0, 10);
  const observationStart = date + 'T20:50:00Z';
  const observationEnd = date + 'T20:59:59Z';
  const closesAt = date + 'T20:30:00Z';
  const resolvesAfter = date + 'T21:15:00Z';
  const captureDeadline = day + 4 * dayMs + (21 * 60 + 15) * 60_000;
  const captureThrough = new Date(captureDeadline).toISOString().replace('.000Z', 'Z');
  const params = new URLSearchParams({ start: observationStart, end: observationEnd, limit: String(archiveRowLimit) });
  const sourceUrl = observationsUrl + '?' + params;
  const ruleData = Object.freeze({
    parserVersion,
    station,
    stationUrl,
    sourceUrl,
    sourceTermsUrl,
    observationStart,
    observationEnd,
    closesAt,
    resolvesAfter,
    captureThrough,
    archiveSelection: 'first accepted exact collection after resolvesAfter through captureThrough',
    reportSelection: 'one PANC raw report with a signed-tenths air-temperature group after RMK, excluding SPECI and NIL',
    remarksGroupPattern: remarksGroupPattern.source,
    unit: 'tenths of a degree Celsius',
    thresholdTenthsCelsius,
    comparison: 'greater or equal',
    archiveRowLimit,
    archiveByteLimit,
    unavailable: 'unresolved',
  });
  return {
    id: 'panc-daily-' + date,
    category: 'Weather',
    question: `Will Anchorage airport report at least −5.0 °C in the 20:50–20:59 UTC window on ${date}?`,
    sourceLabel,
    sourceUrl,
    closesAt,
    resolvesAfter,
    captureThrough,
    rule: 'Use the first accepted archive of the exact NWS window. Yes if the single eligible PANC METAR ' +
      'reports air temperature at least −5.0 °C in its signed-tenths remarks group. No if it reports less. ' +
      'Missing or ambiguous evidence stays unresolved through the collection deadline.',
    ruleData,
    replay: bytes => replayObservationWindow(bytes, ruleData),
  };
}

/** Resolve a published candidate ID with the same rule even after its deadline. */
export function pancEventForDate(date) {
  if (typeof date !== 'string' || !/^\d{4}-\d{2}-\d{2}$/.test(date)) {
    throw new Error('Provide a UTC date in YYYY-MM-DD form.');
  }
  const day = Date.parse(date + 'T00:00:00Z');
  if (!Number.isFinite(day) || new Date(day).toISOString().slice(0, 10) !== date || date > '9999-12-27') {
    throw new Error('Provide a valid UTC date and collection window.');
  }
  return makeCandidate(day);
}

/** Generate draft candidates. This function performs no I/O and schedules no work. */
export function generatePancWeatherCandidates(asOf) {
  if (typeof asOf !== 'string' || !/^20\d{2}-\d{2}-\d{2}T\d{2}:\d{2}:\d{2}(?:\.\d{3})?Z$/.test(asOf)) {
    throw new Error('Provide an explicit UTC timestamp in 2000–2099.');
  }
  const now = Date.parse(asOf);
  if (!Number.isFinite(now) || new Date(now).toISOString().replace('.000Z', 'Z') !== asOf.replace('.000Z', 'Z')) {
    throw new Error('Provide a valid UTC timestamp.');
  }
  const candidates = [];
  const firstDay = Math.floor(now / dayMs) * dayMs;
  const earliestClose = now + minLeadDays * dayMs;
  const latestClose = now + horizonDays * dayMs;
  for (let day = firstDay; day < latestClose; day += dayMs) {
    const closeTime = day + (20 * 60 + 30) * 60_000;
    if (closeTime < earliestClose || closeTime > latestClose) continue;
    candidates.push(makeCandidate(day));
  }
  return candidates;
}
