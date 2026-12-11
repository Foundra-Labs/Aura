import assert from 'node:assert/strict';
import { createHash } from 'node:crypto';
import { readFile } from 'node:fs/promises';
import { test } from 'node:test';
import { stateWeatherCities } from './aura-state-weather-cities.mjs';
import { readCityMetar } from './aura-state-weather-source.mjs';
import { findStateWeatherEvent, stateWeatherDue, stateWeatherPicks } from './aura-state-weather.mjs';
import { upcomingTermsSha256 } from './aura-upcoming-evidence.mjs';

const when = value => Date.parse(value);
const first = when('2026-12-12T18:00:00Z');
const hours = { start: '2026-12-10T18:40:00Z', end: '2026-12-10T18:59:59Z', cutoff: '2026-12-10T23:59:59Z' };
const encode = value => new TextEncoder().encode(JSON.stringify(value));

test('a single public source URL locks 50 distinct cities and verified station normals', async () => {
  const initial = stateWeatherPicks(first);
  assert.equal(initial.length, 50);
  assert.equal(new Set(initial.map(event => event.ruleData.state)).size, 50);
  assert.equal(new Set(initial.map(event => event.sourceUrl)).size, 1);
  assert.equal(new Set(initial.map(event => event.ruleData.station)).size, 50);
  assert.equal(new Set(initial.map(event => event.ruleData.censusPlaceGeoid)).size, 50);
  assert.match(initial.find(event => event.ruleData.state === 'HI').question, /Urban Honolulu/);
  assert.ok(stateWeatherCities.every(city => city.meanTenthsF.length === 12 && city.meanTenthsF.every(Number.isInteger)));
  const anchors = await Promise.all(initial.map(upcomingTermsSha256));
  assert.equal(new Set(anchors).size, 50);
});

test('the board rolls across the cutoff and the collector uses the same exact terms after publication', async () => {
  const original = stateWeatherPicks(first)[0];
  const deadline = when(original.closesAt);
  const lookup = findStateWeatherEvent(original.id);
  assert.equal(await upcomingTermsSha256(lookup), await upcomingTermsSha256(original));
  assert.equal(stateWeatherPicks(deadline).length, 50);
  assert.ok(!stateWeatherPicks(deadline).some(event => event.id === original.id));
  const opens = when(original.resolvesAfter);
  const expires = when(original.captureThrough);
  assert.equal(stateWeatherDue(opens - 1).length, 0);
  assert.equal(stateWeatherDue(opens).length, 50);
  assert.equal(stateWeatherDue(expires).length, 50);
  assert.equal(stateWeatherDue(expires + 1).length, 0);
  assert.equal(await upcomingTermsSha256(stateWeatherDue(opens)[0]), await upcomingTermsSha256(original));
  assert.equal(findStateWeatherEvent('weather-us-dc-2026-12-13'), null);
  assert.equal(findStateWeatherEvent('weather-us-hi-2026-12-32'), null);
});

test('all 50 selected airport records replay from one exact real AWC batch', async () => {
  const file = new URL('../fixtures/aura-state-weather/awc-state-weather-2026-12-10-1900Z.json', import.meta.url);
  const bytes = await readFile(file);
  assert.equal(createHash('sha256').update(bytes).digest('hex'), 'b15fa7cf46a5c10644817d476fa683b374e952b482f1d08b2f4c483b35471db0');
  const readings = new Map(stateWeatherCities.map(({ station }) => [station, readCityMetar(bytes, {
    station, observationStart: hours.start, observationEnd: hours.end, reportThrough: hours.cutoff,
  })]));
  assert.equal(readings.size, 50);
  assert.ok([...readings.values()].every(Number.isInteger));
  assert.equal(readings.get('KLGA'), 89);
  assert.equal(readings.get('KHOU'), 194);
  assert.equal(readings.get('KBFI'), 111);
});

test('a valid temperature is evaluated exactly, including an unusual high result', () => {
  const alaska = findStateWeatherEvent('weather-us-ak-2026-12-13');
  assert.equal(alaska.ruleData.thresholdTenthsF, 194);
  const report = rawOb => ({
    icaoId: 'PANC', obsTime: when('2026-12-13T18:53:00Z') / 1000,
    reportTime: '2026-12-13T18:55:00Z', metarType: 'METAR', rawOb,
  });
  const low = report('METAR PANC 131853Z 00000KT M07/M10 RMK T10711099');
  const equal = report('METAR PANC 131853Z 00000KT M07/M10 RMK T10701099');
  const extreme = report('METAR PANC 131853Z 00000KT 22/05 RMK T02200050');
  assert.equal(alaska.replay(encode([low])).verdict, 'no');
  assert.equal(alaska.replay(encode([equal])).verdict, 'yes');
  assert.equal(alaska.replay(encode([extreme])).verdict, 'yes');
  assert.throws(() => alaska.replay(encode([low, equal])), /Multiple eligible/);
  assert.equal(alaska.replay(encode([])), null);
});
