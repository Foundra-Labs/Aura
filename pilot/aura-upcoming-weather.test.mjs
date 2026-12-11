import assert from 'node:assert/strict';
import { test } from 'node:test';
import { weatherEvent } from './aura-upcoming-weather.mjs';

const encode = value => new TextEncoder().encode(JSON.stringify(value));

function observation(rawMessage, properties = {}, feature = {}) {
  return encode({
    type: 'Feature',
    id: weatherEvent.sourceUrl,
    properties: {
      station: 'https://api.weather.gov/stations/PANC',
      timestamp: '2026-12-14T20:53:00+00:00',
      rawMessage,
      ...properties,
    },
    ...feature,
  });
}

const header = 'PANC 142053Z 00000KT 10SM BKN120 M05/M07 A2929 RMK AO2 SLP922 ';

test('locks source, exact observation and collection times in the rule data', () => {
  const { sourceUrl, closesAt, resolvesAfter, captureThrough, ruleData } = weatherEvent;
  assert.equal(sourceUrl, 'https://api.weather.gov/stations/PANC/observations/2026-12-14T20:53:00+00:00');
  assert.equal(ruleData.sourceUrl, sourceUrl);
  assert.equal(ruleData.parserVersion, 'nws-panc-hourly-metar-tenths-v1');
  assert.equal(ruleData.closesAt, closesAt);
  assert.equal(ruleData.resolvesAfter, resolvesAfter);
  assert.equal(ruleData.captureThrough, captureThrough);
  assert.ok(closesAt < ruleData.observationAt && ruleData.observationAt < resolvesAfter && resolvesAfter < captureThrough);
});

test('replays the signed air temperature in exact tenths against the inclusive threshold', () => {
  assert.deepEqual(weatherEvent.replay(observation(header + 'T10501072 53014', {
    temperature: { unitCode: 'wmoUnit:degC', value: null, qualityControl: 'Z' },
  })), { verdict: 'yes', displayValue: '−5.0 °C' });
  assert.deepEqual(weatherEvent.replay(observation('METAR ' + header + 'T10511069=')),
    { verdict: 'no', displayValue: '−5.1 °C' });
  assert.deepEqual(weatherEvent.replay(observation(header + 'T0005////')),
    { verdict: 'yes', displayValue: '0.5 °C' });
});

test('keeps unavailable readings unresolved without substituting decoded or nearby readings', () => {
  assert.equal(weatherEvent.replay(observation(null)), null);
  assert.equal(weatherEvent.replay(observation(header + '53014', {
    temperature: { unitCode: 'wmoUnit:degC', value: -5, qualityControl: 'V' },
  })), null);
  assert.equal(weatherEvent.replay(observation('SPECI ' + header + 'T10441069')), null);
  assert.equal(weatherEvent.replay(observation('PANC 142053Z NIL')), null);
  assert.equal(weatherEvent.replay(observation(header + 'T10501')), null);
});

test('rejects ambiguity, wrong record identity, malformed payloads, and oversized captures', () => {
  assert.throws(() => weatherEvent.replay(observation(header + 'T10501072 T10491072')), /Ambiguous/);
  assert.throws(() => weatherEvent.replay(observation(header + 'T10501072 RMK AO2')), /Ambiguous/);
  assert.throws(() => weatherEvent.replay(observation(header + 'T10501072', {
    station: 'https://api.weather.gov/stations/PAED',
  })), /locked PANC/);
  assert.throws(() => weatherEvent.replay(observation(header + 'T10501072', {
    timestamp: '2026-12-14T20:55:00+00:00',
  })), /locked PANC/);
  assert.throws(() => weatherEvent.replay(observation(header + 'T10501072', {}, {
    id: 'https://example.com/',
  })), /locked PANC/);
  assert.throws(() => weatherEvent.replay(observation(header.replace('142053Z', '142055Z') + 'T10501072')), /raw METAR/);
  assert.throws(() => weatherEvent.replay(new TextEncoder().encode('<html>oops</html>')), SyntaxError);
  assert.throws(() => weatherEvent.replay(new Uint8Array(256 * 1024 + 1)), /byte length/);
});
