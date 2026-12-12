import assert from 'node:assert/strict';
import { test } from 'node:test';
import { usgsEventForDate } from './aura-rolling-usgs.mjs';
import { createUpcomingEvidence, replayUpcomingEvidence } from './aura-upcoming-evidence.mjs';

const event = usgsEventForDate('2026-12-21');
const opens = Date.parse(event.closesAt);
const closes = Date.parse(event.ruleData.weekEndsBefore);
const capture = Date.parse(event.resolvesAfter);
const deadline = Date.parse(event.captureThrough);
const bytes = value => new TextEncoder().encode(JSON.stringify(value));

function feature(id, time = opens, overrides = {}) {
  return {
    id,
    type: 'Feature',
    properties: { type: 'earthquake', status: 'reviewed', mag: 6, time, updated: time + 1, ...overrides },
  };
}

function catalog(features = [], metadata = {}) {
  return {
    type: 'FeatureCollection',
    metadata: {
      status: 200, url: event.sourceUrl, generated: capture, limit: 20_000, offset: 1, ...metadata,
    },
    features,
  };
}

test('locks each exact inclusive FDSN query to a half-open UTC week', () => {
  assert.equal(event.id, 'usgs-weekly-2026-12-21');
  assert.equal(event.closesAt, '2026-12-21T00:00:00.000Z');
  assert.equal(event.ruleData.weekEndsBefore, '2026-12-28T00:00:00.000Z');
  assert.equal(event.resolvesAfter, '2026-12-31T00:00:00.000Z');
  assert.equal(event.captureThrough, '2027-01-07T00:00:00.000Z');
  const query = new URL(event.sourceUrl);
  assert.equal(query.origin + query.pathname, 'https://earthquake.usgs.gov/fdsnws/event/1/query');
  assert.deepEqual(Object.fromEntries(query.searchParams), {
    format: 'geojson',
    starttime: '2026-12-21T00:00:00.000Z',
    endtime: '2026-12-27T23:59:59.999Z',
    minmagnitude: '6',
    eventtype: 'earthquake',
    orderby: 'time-asc',
    limit: '20000',
    offset: '1',
  });
  assert.equal(usgsEventForDate('2026-12-28').ruleData.weekEndsBefore, '2027-01-04T00:00:00.000Z');
  for (const invalid of ['2026-12-20', '2026-12-22', '2026-11-31', '2026-12-21T00:00:00Z', '2026-12-21\n']) {
    assert.throws(() => usgsEventForDate(invalid), /UTC Monday/);
  }
});

test('counts reviewed M6.0+ earthquakes at both included boundaries', () => {
  const rows = [feature('at-start'), feature('last-ms', closes - 1, { mag: 6.02 })];
  assert.deepEqual(event.replay(bytes(catalog(rows))), {
    verdict: 'yes', displayValue: '2 reviewed M6.0+ earthquakes',
  });
  for (const time of [opens - 1, closes]) {
    assert.throws(() => event.replay(bytes(catalog([feature('outside', time)]))), /ambiguous USGS event/);
  }
  assert.throws(() => event.replay(bytes(catalog([feature('below', opens, { mag: 5.99 })]))), /ambiguous USGS event/);
});

test('only a complete empty catalog from the capture window resolves No', () => {
  const empty = { verdict: 'no', displayValue: '0 reviewed M6.0+ earthquakes' };
  assert.deepEqual(event.replay(bytes(catalog())), empty);
  assert.deepEqual(event.replay(bytes(catalog([], { generated: deadline, count: 0 }))), empty);
  for (const generated of [capture - 1, deadline + 1]) {
    assert.equal(event.replay(bytes(catalog([], { generated }))), null);
  }
  assert.throws(() => event.replay(new Uint8Array()), /Invalid USGS capture length/);
  assert.throws(() => event.replay(bytes({ status: 204 })), /complete USGS catalog/);
  assert.throws(() => event.replay(bytes(catalog([], { count: 1 }))), /complete USGS catalog/);
  assert.throws(() => event.replay(bytes(catalog(Array(20_000).fill(null)))), /complete USGS catalog/);
});

test('catalog generation cannot postdate the recorded capture', async () => {
  const original = bytes(catalog([], { generated: capture + 1 }));
  const early = new Date(capture).toISOString();
  const exact = new Date(capture + 1).toISOString();
  assert.equal(await createUpcomingEvidence(event, original, early), null);
  const archive = await createUpcomingEvidence(event, original, exact);
  assert.equal((await replayUpcomingEvidence(event, archive)).verdict, 'no');
});

test('matches the official echoed query despite encoding order and rejects different scope', () => {
  const original = new URL(event.sourceUrl);
  const reversed = new URLSearchParams([...original.searchParams].reverse());
  const echo = `${original.origin}${original.pathname}?${reversed}`.replaceAll('%3A', '%3a');
  assert.equal(event.replay(bytes(catalog([], { url: echo }))).verdict, 'no');
  for (const metadata of [
    { status: 503 },
    { limit: 1000 },
    { offset: 2 },
    { url: event.sourceUrl.replace('https:', 'http:') },
    { url: event.sourceUrl.replace('minmagnitude=6', 'minmagnitude=7') },
    { url: event.sourceUrl + '&reviewstatus=reviewed' },
    { url: event.sourceUrl + '&maxlatitude=10' },
    { url: event.sourceUrl + '&eventtype=earthquake' },
  ]) {
    assert.throws(() => event.replay(bytes(catalog([], metadata))), /complete USGS catalog/);
  }
});

test('automatic, duplicate, and malformed candidates never resolve the week', () => {
  const reviewed = feature('reviewed');
  const automatic = feature('automatic', opens + 1, { status: 'automatic' });
  assert.equal(event.replay(bytes(catalog([automatic]))), null);
  assert.equal(event.replay(bytes(catalog([reviewed, automatic]))), null);
  for (const features of [
    [reviewed, reviewed],
    [automatic, reviewed],
    [feature('explosion', opens, { type: 'explosion' })],
    [feature('no-magnitude', opens, { mag: null })],
    [feature('status-unknown', opens, { status: 'deleted' })],
    [feature('postdated-update', opens, { updated: capture + 1 })],
  ]) {
    assert.throws(() => event.replay(bytes(catalog(features))), /ambiguous USGS event/);
  }
});
