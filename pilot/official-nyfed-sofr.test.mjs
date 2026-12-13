import assert from 'node:assert/strict';
import { readFile } from 'node:fs/promises';
import test from 'node:test';
import { nyFedSofrExample, replayNyFedSofrExample } from './official-nyfed-sofr.mjs';

const capture = await readFile(new URL('./nyfed-sofr-2025-01-02.json', import.meta.url));
const mutate = change => {
  const document = JSON.parse(capture.toString('utf8'));
  change(document);
  return Buffer.from(JSON.stringify(document));
};

test('replays the pinned NY Fed SOFR effective date as integer basis points', async () => {
  assert.deepEqual(await replayNyFedSofrExample(capture), {
    sourceId: 'nyfed-sofr',
    recordId: '2025-01-02',
    observedValue: 440,
    displayValue: '4.40%',
    sha256: 'e22ac63546e71e912920e9a62be9a204338281bbb30dbf13a1bd7c0ac9fb4713',
  });
});

test('rejects changed bytes even when the SOFR value is unchanged', async () => {
  await assert.rejects(replayNyFedSofrExample(Buffer.concat([capture, Buffer.from('\n')])), /pinned capture/);
  await assert.rejects(replayNyFedSofrExample(mutate(document => { document.refRates[0].percentPercentile1 = 4.29; })), /pinned capture/);
});

test('rejects a missing or duplicated record', async () => {
  await assert.rejects(replayNyFedSofrExample(mutate(document => { document.refRates = []; })), /exactly one/);
  await assert.rejects(replayNyFedSofrExample(mutate(document => { document.refRates.push(document.refRates[0]); })), /exactly one/);
});

test('rejects a different date, rate type, revision, or unit representation', async () => {
  for (const [key, value] of [['effectiveDate', '2025-01-03'], ['type', 'SOFR30DAYAVG'], ['revisionIndicator', 'R']]) {
    await assert.rejects(replayNyFedSofrExample(mutate(document => { document.refRates[0][key] = value; })), /date, rate type, or revision/);
  }
  for (const value of ['4.40%', 0.044]) {
    await assert.rejects(replayNyFedSofrExample(mutate(document => { document.refRates[0].percentRate = value; })), /whole basis points/);
  }
});
