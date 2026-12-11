import assert from 'node:assert/strict';
import { readFile } from 'node:fs/promises';
import { test } from 'node:test';
import { historicalOracleExamples } from './aura-historical-oracles.mjs';

const directory = new URL('../fixtures/aura-board-replay/', import.meta.url);
const expected = [
  {
    id: 'chelyabinsk-impact-energy',
    sourceHost: 'ssd-api.jpl.nasa.gov',
    file: 'nasa-chelyabinsk-fireball.json',
    displayValue: '441 kt TNT equivalent (estimated)',
    change: ['"441"', '"399"'],
  },
  {
    id: 'sandy-battery-water-level',
    sourceHost: 'api.tidesandcurrents.noaa.gov',
    file: 'noaa-sandy-battery-water-level.json',
    displayValue: '4.284 m above MLLW at 01:24 UTC',
    change: ['"4.284"', '"4.283"'],
  },
];

test('official archive examples expose stable records and replay exact values', async () => {
  assert.deepEqual(historicalOracleExamples.map(example => example.id), expected.map(record => record.id));
  for (const [index, example] of historicalOracleExamples.entries()) {
    const record = expected[index];
    assert.equal(new URL(example.sourceUrl).hostname, record.sourceHost);
    assert.equal(example.capturePath, '/markets/replay/' + record.file);
    const bytes = await readFile(new URL(record.file, directory));
    assert.deepEqual(await example.replay(bytes), {
      sha256: example.sha256,
      displayValue: record.displayValue,
      verdict: 'yes',
    });
  }
});

test('official archive examples fail closed on changed values, truncated input, and the wrong archive', async () => {
  for (const [index, example] of historicalOracleExamples.entries()) {
    const record = expected[index];
    const bytes = await readFile(new URL(record.file, directory));
    const original = bytes.toString('utf8');
    assert.ok(original.includes(record.change[0]));
    const changed = Buffer.from(original.replace(...record.change));
    assert.equal(changed.byteLength, bytes.byteLength);
    await assert.rejects(example.replay(changed), /SHA-256/);
    await assert.rejects(example.replay(bytes.subarray(0, -1)), /byte length/);
    const wrong = await readFile(new URL(expected[1 - index].file, directory));
    await assert.rejects(example.replay(wrong), /pinned record/);
  }
});
