import assert from 'node:assert/strict';
import { test } from 'node:test';
import { readCityMetar } from './aura-state-weather-source.mjs';

const rule = {
  station: 'KBFI',
  observationStart: '2026-12-10T18:40:00Z',
  observationEnd: '2026-12-10T18:59:59.000Z',
  reportThrough: '2026-12-10T19:15:00Z',
};

function encode(...rows) {
  return new TextEncoder().encode(JSON.stringify(rows));
}

function metar(body, fields = {}) {
  return {
    icaoId: 'KBFI',
    metarType: 'METAR',
    obsTime: Date.parse('2026-12-10T18:53:00Z') / 1000,
    reportTime: '2026-12-10T19:00:00.000Z',
    rawOb: 'METAR KBFI 101853Z ' + body,
    ...fields,
  };
}

test('reads the exact signed tenths from one on-time routine METAR for the chosen station', () => {
  const actual = metar('11/06 RMK AO2 T01110061');
  const special = metar('M50/M60 RMK T15061600', { metarType: 'SPECI' });
  const other = metar('M40/M50 RMK T14001500', { icaoId: 'KLGA' });
  const late = metar('01/M01 RMK T00081011', { reportTime: '2026-12-10T19:15:00.001Z' });
  assert.equal(readCityMetar(encode(other, special, late, actual), rule), 111);
  assert.equal(readCityMetar(encode(actual), rule, Date.parse(actual.reportTime) - 1), null);
  assert.equal(readCityMetar(encode(actual), rule, Date.parse(actual.reportTime)), 111);
  assert.equal(readCityMetar(encode(metar('M05/M07 RMK T10501069=', {
    reportTime: '2026-12-10T19:15:00Z',
  })), rule), -50);
  assert.equal(readCityMetar(encode(metar('RMK T1000////')), rule), 0);
  assert.equal(readCityMetar(encode(metar('M55/M63 RMK T15531628')), rule), -553);
  assert.equal(readCityMetar(encode(metar('54/05 RMK T05440052')), rule), 544);
});

test('keeps absent, imprecise, special, out-of-window, and late records unresolved', () => {
  const special = metar('09/06 RMK T00890061', { metarType: 'SPECI' });
  const late = metar('09/06 RMK T00890061', { reportTime: '2026-12-10T19:16:00Z' });
  const outOfWindow = metar('09/06 RMK T00890061', {
    obsTime: Date.parse('2026-12-10T18:39:59Z') / 1000,
  });
  assert.equal(readCityMetar(encode(), rule), null);
  assert.equal(readCityMetar(encode(special, late, outOfWindow, metar('09/06 RMK AO2'), metar('NIL')), rule), null);
});

test('rejects conflicts, duplicate matches, malformed records, and mismatched raw identity', () => {
  const first = metar('09/06 RMK T00890061');
  const second = metar('10/06 RMK T00990061');
  assert.throws(() => readCityMetar(encode(first, second), rule), /Multiple eligible/);
  assert.throws(() => readCityMetar(encode(first, first), rule), /Multiple eligible/);
  assert.throws(() => readCityMetar(encode(metar('09/06 RMK T00890061 T00900061')), rule), /Ambiguous precise/);
  assert.throws(() => readCityMetar(encode(metar('09/06 RMK T00960061')), rule), /temperatures disagree/);
  assert.equal(readCityMetar(encode(metar('09/06 RMK T00950061')), rule), 95);
  assert.throws(() => readCityMetar(encode(metar('09/06 RMK T00896')), rule), /Malformed precise/);
  assert.throws(() => readCityMetar(encode(metar('09/06 RMK T00890061', {
    rawOb: 'METAR KHOU 101853Z 09/06 RMK T00890061',
  })), rule), /raw METAR/);
  assert.throws(() => readCityMetar(encode(metar('09/06 RMK T00890061', {
    rawOb: 'METAR KBFI 101854Z 09/06 RMK T00890061',
  })), rule), /raw METAR/);
  assert.throws(() => readCityMetar(encode(metar('09/06 RMK T00890061', {
    reportTime: '2026-12-10T18:52:00.000Z',
  })), rule), /precedes/);
  assert.throws(() => readCityMetar(encode(first), { ...rule, observationStart: '2026-02-30T18:40:00Z' }), /UTC/);
  assert.throws(() => readCityMetar(encode(...Array(400).fill(first)), rule), /result cap/);
  assert.throws(() => readCityMetar(new Uint8Array(256 * 1024 + 1), rule), /byte length/);
});
