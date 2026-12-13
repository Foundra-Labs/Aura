import assert from 'node:assert/strict';
import { createHash } from 'node:crypto';
import { mkdtemp, readFile, rm } from 'node:fs/promises';
import { tmpdir } from 'node:os';
import { join } from 'node:path';
import test from 'node:test';
import { spaceEventForDate } from './aura-rolling-space.mjs';
import { createUpcomingEvidence, replayUpcomingEvidence } from './aura-upcoming-evidence.mjs';
import { collectUpcomingEvidence } from '../scripts/collect-upcoming-evidence.mjs';

const date = '2026-12-10';
const event = spaceEventForDate(date);
const capturedAt = '2026-12-11T07:49:38.929Z';
const syntheticCaptureTime = '2026-12-11T00:10:00.000Z';

function rowsForDate(values, day = date) {
  return values.map((Kp, index) => ({
    time_tag: `${day}T${String(index * 3).padStart(2, '0')}:00:00`,
    Kp,
    a_running: 7,
    station_count: 8,
  }));
}

function encode(rows) {
  return new TextEncoder().encode(JSON.stringify(rows));
}

function flatDay(value) {
  return rowsForDate(Array(8).fill(value));
}

test('locks a deterministic UTC day and three-day collection window', () => {
  assert.deepEqual(event.ruleData, spaceEventForDate(date).ruleData);
  assert.equal(event.id, 'space-kp-2026-12-10');
  assert.equal(event.category, 'Space weather');
  assert.match(event.question, /Will NOAA report an estimated planetary Kp/);
  assert.equal(event.closesAt, '2026-12-10T00:00:00Z');
  assert.equal(event.resolvesAfter, '2026-12-11T00:00:00Z');
  assert.equal(event.captureThrough, '2026-12-14T00:00:00Z');
  assert.equal(spaceEventForDate('2028-02-29').captureThrough, '2028-03-04T00:00:00Z');
  assert.equal(spaceEventForDate('2026-12-31').resolvesAfter, '2027-01-01T00:00:00Z');
  for (const invalid of ['2026-02-29', '2026-04-31', '2026-1-01', '2026-12-11T00:00:00Z', '9999-12-28', 0]) {
    assert.throws(() => spaceEventForDate(invalid), /UTC/);
  }
});

test('compares the full UTC window against an inclusive Kp threshold', () => {
  const below = flatDay(4.67);
  const surrounding = [...rowsForDate([9], '2026-12-09'), ...rowsForDate([9], '2026-12-11')];
  assert.deepEqual(event.replay(encode([...below, ...surrounding].reverse())), {
    verdict: 'no',
    displayValue: 'NOAA reported estimated Kp up to 4.67 (8 of 8 UTC bins)',
  });
  below[7].Kp = 5;
  assert.deepEqual(event.replay(encode(below)), {
    verdict: 'yes',
    displayValue: 'NOAA reported estimated Kp up to 5 (8 of 8 UTC bins)',
  });
  below[2].Kp = 7.33;
  assert.equal(event.replay(encode(below)).displayValue, 'NOAA reported estimated Kp up to 7.33 (8 of 8 UTC bins)');
  assert.equal(event.replay(encode(below.slice(0, 7))), null);
  assert.equal(event.replay(encode(surrounding)), null);
  assert.equal(event.replay(encode([])), null);
});

test('rejects duplicates, invalid dates, off-grid bins and malformed values', () => {
  const rows = flatDay(5);
  assert.throws(() => event.replay(encode([...rows, rows[0]])), /Duplicate/);
  assert.throws(() => event.replay(encode([...rows, { ...rows[0], Kp: 4 }])), /Duplicate/);
  for (const bad of [
    { time_tag: '2026-12-10T00:30:00' }, { time_tag: '2026-12-10T00:00:00Z' },
    { time_tag: '2026-11-31T00:00:00' }, { Kp: '5.00' }, { Kp: null }, { Kp: -0.33 }, { Kp: 9.33 },
  ]) {
    assert.throws(() => event.replay(encode([{ ...rows[0], ...bad }, ...rows.slice(1)])), /Malformed|UTC calendar/);
  }
  assert.throws(() => event.replay(encode({ data: rows })), /bounded/);
  assert.throws(() => event.replay(encode(Array(97).fill(rows[0]))), /bounded/);
  assert.throws(() => event.replay(new Uint8Array(32 * 1024 + 1)), /byte length/);
  assert.throws(() => event.replay(new Uint8Array([0xff])), /utf-8/i);
});

test('replays archived NOAA bytes for a complete historical day and an incomplete current day', async () => {
  const officialBytes = await readFile(new URL('../fixtures/aura-space-weather/noaa-kp.json', import.meta.url));
  const officialSha256 = '598b26d67b5733fbd021dfb51e211eed42e7ff0fd93e4d0a6d8ed1ff624bc765';
  assert.equal(createHash('sha256').update(officialBytes).digest('hex'), officialSha256);
  const bundle = await createUpcomingEvidence(event, officialBytes, capturedAt);
  assert.equal(bundle.evidenceSha256, officialSha256);
  assert.deepEqual(Buffer.from(bundle.captureBase64, 'base64'), officialBytes);
  assert.deepEqual(await replayUpcomingEvidence(spaceEventForDate(date), bundle), {
    verdict: 'no',
    displayValue: 'NOAA reported estimated Kp up to 2.33 (8 of 8 UTC bins)',
    capturedAt,
    evidenceSha256: officialSha256,
  });
  assert.equal(spaceEventForDate('2026-12-11').replay(officialBytes), null);
  assert.equal((await createUpcomingEvidence(event, officialBytes, '2026-12-14T00:00:00.000Z')).verdict, 'no');
  await assert.rejects(createUpcomingEvidence(event, officialBytes, '2026-12-10T23:59:59.999Z'), /outside/);
  await assert.rejects(createUpcomingEvidence(event, officialBytes, '2026-12-14T00:00:00.001Z'), /outside/);
});

test('shared collector skips incomplete and malformed bytes then preserves the first valid capture', async () => {
  const directory = await mkdtemp(join(tmpdir(), 'space-kp-test-'));
  try {
    const first = encode(flatDay(5));
    const later = encode(flatDay(4.67));
    let fetchCount = 0;
    let now = '2026-12-10T23:59:59.999Z';
    let bytes = encode(rowsForDate([5]));
    const collect = () => collectUpcomingEvidence(directory, {
      events: [event],
      now: () => new Date(now),
      fetcher: async (url, init) => {
        fetchCount++;
        assert.equal(url, event.sourceUrl);
        assert.equal(init.redirect, 'error');
        return new Response(bytes);
      },
    });
    assert.deepEqual(await collect(), [{ id: event.id, status: 'too-early' }]);
    assert.equal(fetchCount, 0);
    now = syntheticCaptureTime;
    assert.deepEqual(await collect(), [{ id: event.id, status: 'pending' }]);
    bytes = encode([...flatDay(5), flatDay(5)[0]]);
    assert.deepEqual(await collect(), [{ id: event.id, status: 'failed', phase: 'validate evidence' }]);
    bytes = first;
    assert.deepEqual(await collect(), [{ id: event.id, status: 'captured' }]);
    bytes = later;
    assert.deepEqual(await collect(), [{ id: event.id, status: 'exists' }]);
    assert.equal(fetchCount, 3);

    const archive = JSON.parse(await readFile(join(directory, 'evidence', `${event.id}.json`), 'utf8'));
    assert.deepEqual(Buffer.from(archive.captureBase64, 'base64'), Buffer.from(first));
    assert.equal(archive.capturedAt, syntheticCaptureTime);
    assert.equal((await replayUpcomingEvidence(event, archive)).verdict, 'yes');
  } finally {
    await rm(directory, { recursive: true, force: true });
  }
});
