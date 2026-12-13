const station = 'PANC';
const stationUrl = 'https://api.weather.gov/stations/PANC';
const observationAt = '2026-12-14T20:53:00Z';
const sourceTimestamp = '2026-12-14T20:53:00+00:00';
const sourceUrl = stationUrl + '/observations/' + sourceTimestamp;
const metarTime = '142053Z';
const closesAt = '2026-12-14T20:30:00Z';
const resolvesAfter = '2026-12-14T21:15:00Z';
const captureThrough = '2026-12-18T21:15:00Z';
const thresholdTenthsCelsius = -50;
const maxBytes = 256 * 1024;
const parserVersion = 'nws-panc-hourly-metar-tenths-v1';
const remarksGroupPattern = /^T([01])([0-9]{3})(?:[01][0-9]{3}|\/\/\/\/)?$/;

function replayWeather(bytes) {
  if (!(bytes instanceof Uint8Array) || !bytes.byteLength || bytes.byteLength > maxBytes) {
    throw new Error('Invalid NWS capture byte length.');
  }
  const record = JSON.parse(new TextDecoder('utf-8', { fatal: true }).decode(bytes));
  const observation = record?.properties;
  if (record?.type !== 'Feature' || record.id !== sourceUrl ||
      observation?.station !== stationUrl || observation.timestamp !== sourceTimestamp) {
    throw new Error('The NWS capture does not match the locked PANC observation.');
  }
  if (observation.rawMessage == null || observation.rawMessage === '') return null;
  if (typeof observation.rawMessage !== 'string') throw new Error('Invalid NWS METAR text.');

  const tokens = observation.rawMessage.trim().replace(/=$/, '').trimEnd().split(/\s+/);
  if (tokens[0] === 'SPECI') return null;
  const header = tokens[0] === 'METAR' ? 1 : 0;
  if (tokens[header] !== station || tokens[header + 1] !== metarTime) {
    throw new Error('The raw METAR station or time does not match the locked observation.');
  }
  if (tokens.includes('NIL')) return null;
  const remarks = tokens.indexOf('RMK', header + 2);
  if (remarks < 0) return null;
  if (tokens.indexOf('RMK', remarks + 1) !== -1) throw new Error('Ambiguous METAR remarks.');

  const candidates = tokens.slice(remarks + 1).filter(token => /^T[0-9]/.test(token));
  if (candidates.length > 1) throw new Error('Ambiguous METAR temperature groups.');
  const match = remarksGroupPattern.exec(candidates[0] ?? '');
  if (!match) return null;

  const tenthsCelsius = Number(match[2]) * (match[1] === '1' ? -1 : 1);
  const displaySign = tenthsCelsius < 0 ? '−' : '';
  return {
    verdict: tenthsCelsius >= thresholdTenthsCelsius ? 'yes' : 'no',
    displayValue: `${displaySign}${(Math.abs(tenthsCelsius) / 10).toFixed(1)} °C`,
  };
}

export const weatherEvent = {
  id: 'anchorage-panc-temperature-2026-12-14',
  category: 'Weather',
  question: 'Will Anchorage airport report at least −5.0 °C at 11:53 a.m. AKST on December 14?',
  sourceLabel: 'NOAA National Weather Service · PANC airport METAR',
  sourceUrl,
  closesAt,
  resolvesAfter,
  captureThrough,
  rule: 'Use the first valid archived NWS capture of the exact PANC 11:53 a.m. AKST observation. ' +
    'Yes if the air temperature in its single signed-tenths METAR remarks group is at least −5.0 °C. ' +
    'A lower reading resolves No. Missing or ambiguous evidence stays unresolved through the December 18 collection cutoff.',
  ruleData: {
    parserVersion,
    provider: 'NOAA National Weather Service observation GeoJSON',
    sourceUrl,
    station,
    stationUrl,
    observationAt,
    sourceTimestamp,
    metarTime,
    closesAt,
    resolvesAfter,
    captureThrough,
    archiveSelection: 'first valid captured exact source response from resolvesAfter through captureThrough',
    reportSelection: 'routine METAR only, no special report or nearby observation fallback',
    observationField: 'properties.rawMessage',
    reading: 'air temperature in the single signed-tenths T group after RMK',
    remarksGroupPattern: remarksGroupPattern.source,
    maxBytes,
    unit: 'tenths of a degree Celsius',
    comparison: 'greater or equal',
    thresholdTenthsCelsius,
    unavailable: 'unresolved',
  },
  replay: replayWeather,
};
