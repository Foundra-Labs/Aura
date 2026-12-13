import assert from 'node:assert/strict';
import { test } from 'node:test';
import { generatePancWeatherCandidates, pancEventForDate } from './aura-rolling-weather.mjs';

const asOf = '2026-12-11T20:30:00Z';
const [weather] = generatePancWeatherCandidates(asOf);
const encode = record => new TextEncoder().encode(JSON.stringify(record));

function entry(minute, rawMessage, properties = {}) {
  const station = 'https://api.weather.gov/stations/PANC';
  const timestamp = `2026-12-12T20:${minute}:00+00:00`;
  return {
    type: 'Feature',
    id: station + '/observations/' + timestamp,
    properties: { station, timestamp, rawMessage, ...properties },
  };
}

function archive(...features) {
  return encode({
    type: 'FeatureCollection',
    features,
    pagination: { next: 'https://api.weather.gov/stations/PANC/observations?cursor=ignored' },
  });
}

test('generates one draft per UTC day with stable exact source URLs and at least 24 hours of lead time', () => {
  const candidates = generatePancWeatherCandidates(asOf);
  const closeTimes = candidates.map(candidate => candidate.closesAt);
  assert.equal(closeTimes[0], '2026-12-12T20:30:00Z');
  assert.equal(closeTimes.at(-1), '2026-12-18T20:30:00Z');
  assert.equal(weather.id, 'panc-daily-2026-12-12');
  assert.equal(weather.sourceUrl, 'https://api.weather.gov/stations/PANC/observations?' +
    'start=2026-12-12T20%3A50%3A00Z&end=2026-12-12T20%3A59%3A59Z&limit=16');
  assert.equal(weather.ruleData.sourceUrl, weather.sourceUrl);
  assert.equal(weather.ruleData.resolvesAfter, '2026-12-12T21:15:00Z');
  assert.equal(weather.ruleData.captureThrough, '2026-12-16T21:15:00Z');
  assert.deepEqual(weather.ruleData, pancEventForDate('2026-12-12').ruleData);
  assert.equal(pancEventForDate('2026-12-04').id, 'panc-daily-2026-12-04');
  assert.throws(() => pancEventForDate('2026-02-30'), /valid UTC date/);
  assert.throws(() => pancEventForDate('2026-12-12T20:50:00Z'), /YYYY-MM-DD/);
  assert.deepEqual(candidates.map(({ ruleData }) => ruleData),
    generatePancWeatherCandidates('2026-12-11T20:30:00.000Z').map(({ ruleData }) => ruleData));
  assert.equal(generatePancWeatherCandidates('2026-12-11T20:30:00.001Z')[0].closesAt, '2026-12-13T20:30:00Z');
  assert.equal(generatePancWeatherCandidates('2026-12-31T20:30:00Z')[0].closesAt, '2027-01-01T20:30:00Z');
  assert.throws(() => generatePancWeatherCandidates('2026-02-30T00:00:00Z'), /valid UTC timestamp/);
  assert.throws(() => generatePancWeatherCandidates('2026-12-11T13:30:00-07:00'), /explicit UTC timestamp/);
});

test('selects the single eligible raw report without assuming the exact METAR minute', () => {
  const report = entry('54', 'PANC 122054Z M05/M09 RMK AO2 T10501089');
  const special = entry('51', 'SPECI PANC 122051Z M04/M07 RMK T10401069');
  const decodedOnly = entry('55', '', { temperature: { value: 20, qualityControl: 'V' } });
  const rawWithoutTenths = entry('50', 'PANC 122050Z M04/M07 RMK AO2');
  assert.deepEqual(weather.replay(archive(decodedOnly, report, special, rawWithoutTenths)),
    { verdict: 'yes', displayValue: '−5.0 °C' });
  assert.deepEqual(weather.replay(archive(entry('56', 'METAR PANC 122056Z RMK AO2 T1051='))),
    { verdict: 'no', displayValue: '−5.1 °C' });
  assert.equal(weather.replay(archive(decodedOnly, special, rawWithoutTenths)), null);
  assert.equal(weather.replay(archive()), null);
});

test('fails closed on ambiguous, malformed, capped or unrelated evidence', () => {
  const one = entry('54', 'PANC 122054Z RMK AO2 T10501089');
  const two = entry('56', 'PANC 122056Z RMK AO2 T10511089');
  assert.throws(() => weather.replay(archive(one, two)), /Multiple eligible/);
  assert.throws(() => weather.replay(archive(one, one)), /duplicate/);
  assert.throws(() => weather.replay(archive(entry('54', 'PANC 122054Z RMK T10501089 T10601089'))), /Ambiguous/);
  assert.throws(() => weather.replay(archive(entry('54', 'PANC 122054Z RMK T5050'))), /Malformed/);
  assert.throws(() => weather.replay(archive(entry('54', 'PANC 122055Z RMK T10501089'))), /differs/);
  assert.throws(() => weather.replay(archive(entry('49', 'PANC 122049Z RMK T10501089'))), /outside/);
  assert.throws(() => weather.replay(archive(entry('54', 'PANC 122054Z RMK T10501089', {
    station: 'https://api.weather.gov/stations/PAED',
  }))), /identity/);
  assert.throws(() => weather.replay(archive(...Array(16).fill(one))), /observation limit/);
  assert.throws(() => weather.replay(new Uint8Array(256 * 1024 + 1)), /byte length/);
});
