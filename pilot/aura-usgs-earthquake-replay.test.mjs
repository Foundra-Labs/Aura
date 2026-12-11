import assert from 'node:assert/strict';
import { readFile } from 'node:fs/promises';
import { test } from 'node:test';
import { sourceUrl, verifiedLeanInput } from './aura-usgs-archive.mjs';

const capture = await readFile(new URL('../fixtures/usgs-ridgecrest-2019/ci38457511.csv', import.meta.url));

test('USGS capture supplies the exact reviewed edition and integer magnitude to Lean', async () => {
  assert.deepEqual(await verifiedLeanInput(capture), {
    observation: {
      source: sourceUrl,
      eventId: 'ci38457511',
      originUtc: '2019-07-06T03:19:53.040Z',
      updatedUtc: '2026-12-03T15:28:54.745Z',
      network: 'ci',
      magnitudeSource: 'ci',
      eventType: 'earthquake',
      magnitudeType: 'mw',
      reviewStatus: 'reviewed',
      magnitudeHundredths: 710,
    },
    thresholdHundredths: 710,
  });
});

test('the pinned archive rejects a modified magnitude, record, review status, or revision', async () => {
  const original = capture.toString('utf8');
  for (const [field, replacement] of [
    [',7.1,', ',7.0,'],
    [',ci38457511,', ',ci38457512,'],
    [',reviewed,', ',revisedx,'],
    ['2026-12-03T15:28:54.745Z', '2026-12-04T15:28:54.745Z'],
  ]) {
    assert.ok(original.includes(field));
    const changed = Buffer.from(original.replace(field, replacement));
    assert.equal(changed.length, capture.length);
    await assert.rejects(() => verifiedLeanInput(changed), /byte pin does not match/);
  }
  await assert.rejects(() => verifiedLeanInput(capture.subarray(0, -1)), /byte pin does not match/);
});
