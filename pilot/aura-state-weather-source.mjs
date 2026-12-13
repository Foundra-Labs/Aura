const maxCaptureBytes = 256 * 1024;
const providerRecordLimit = 400;
const preciseTemperature = /^T([01])([0-9]{3})(?:[01][0-9]{3}|\/\/\/\/)?$/;
const roundedTemperature = /^(M?)([0-9]{2})\/(?:M?[0-9]{2}|\/\/)?$/;

function utcTime(value, field) {
  if (typeof value !== 'string' || !/^\d{4}-\d{2}-\d{2}T\d{2}:\d{2}:\d{2}(?:\.\d{3})?Z$/.test(value)) {
    throw new Error(`Invalid UTC ${field}.`);
  }
  const time = Date.parse(value);
  const canonical = value.includes('.') ? value : value.replace(/Z$/, '.000Z');
  if (!Number.isFinite(time) || new Date(time).toISOString() !== canonical) throw new Error(`Invalid UTC ${field}.`);
  return time;
}

function metarTemperature(message, station, observed) {
  if (message == null || message === '') return null;
  if (typeof message !== 'string') throw new Error('Invalid raw AWC METAR.');
  const tokens = message.trim().replace(/=$/, '').trimEnd().split(/\s+/);
  const clock = new Date(observed).toISOString();
  const rawTime = clock.slice(8, 10) + clock.slice(11, 13) + clock.slice(14, 16) + 'Z';
  if (tokens[0] !== 'METAR' || tokens[1] !== station || tokens[2] !== rawTime) {
    throw new Error('The raw METAR station or time differs from its AWC record.');
  }
  if (tokens.includes('NIL')) return null;
  const remarks = tokens.indexOf('RMK', 3);
  if (remarks < 0) return null;
  if (tokens.indexOf('RMK', remarks + 1) !== -1) throw new Error('Ambiguous raw METAR remarks.');
  const groups = tokens.slice(remarks + 1).filter(token => /^T[0-9]/.test(token));
  if (groups.length === 0) return null;
  if (groups.length !== 1) throw new Error('Ambiguous precise METAR temperature.');
  const match = preciseTemperature.exec(groups[0]);
  if (!match) throw new Error('Malformed precise METAR temperature.');
  const magnitude = Number(match[2]);
  const tenths = match[1] === '1' && magnitude !== 0 ? -magnitude : magnitude;

  const rounded = tokens.slice(3, remarks).map(token => roundedTemperature.exec(token)).filter(Boolean);
  if (rounded.length > 1) throw new Error('Ambiguous rounded METAR temperature.');
  if (rounded.length === 1) {
    const degrees = Number(rounded[0][2]) * (rounded[0][1] === 'M' ? -1 : 1);
    if (Math.abs(degrees * 10 - tenths) > 5) throw new Error('Rounded and precise METAR temperatures disagree.');
  }
  return tenths;
}

/** Replay one station from an archived AWC batch. The caller binds bytes to the official request. */
export function readCityMetar(bytes, { station, observationStart, observationEnd, reportThrough }, capturedAt = Infinity) {
  if (typeof station !== 'string' || !/^[A-Z]{4}$/.test(station)) throw new Error('Invalid ICAO station.');
  const start = utcTime(observationStart, 'observation start');
  const end = utcTime(observationEnd, 'observation end');
  const cutoff = utcTime(reportThrough, 'report cutoff');
  if (start > end || end > cutoff) throw new Error('Invalid METAR observation or report window.');

  if (!(bytes instanceof Uint8Array) || bytes.byteLength === 0 || bytes.byteLength > maxCaptureBytes) {
    throw new Error('Invalid AWC capture byte length.');
  }
  const rows = JSON.parse(new TextDecoder('utf-8', { fatal: true }).decode(bytes));
  if (!Array.isArray(rows)) throw new Error('Expected an AWC METAR array.');
  if (rows.length >= providerRecordLimit) throw new Error('The AWC result cap prevents a complete check.');

  let reading = null;
  for (const row of rows) {
    if (typeof row?.icaoId !== 'string' || !/^[A-Z0-9]{4}$/.test(row.icaoId)) {
      throw new Error('Invalid station identity in the AWC capture.');
    }
    if (row.icaoId !== station) continue;
    if (!Number.isSafeInteger(row.obsTime)) throw new Error('Invalid AWC observation time.');
    const observed = row.obsTime * 1000;
    if (observed < start || observed > end || row.metarType === 'SPECI') continue;
    if (row.metarType !== 'METAR') throw new Error('Invalid AWC report type.');
    const reported = utcTime(row.reportTime, 'AWC report time');
    if (reported < observed) throw new Error('The AWC report time precedes its routine observation.');
    if (reported > Math.min(cutoff, capturedAt)) continue;

    const next = metarTemperature(row.rawOb, station, observed);
    if (next === null) continue;
    if (reading !== null) throw new Error('Multiple eligible routine METARs for the locked station and window.');
    reading = next;
  }
  return reading;
}
