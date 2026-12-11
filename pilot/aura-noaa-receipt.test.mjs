import assert from 'node:assert/strict';
import { spawnSync } from 'node:child_process';
import { mkdtemp, readFile, rm, writeFile } from 'node:fs/promises';
import { tmpdir } from 'node:os';
import { basename, join } from 'node:path';
import { test } from 'node:test';
import { createHistoricalNoaaReceipt, noaaReceiptPath, verifyNoaaReceipt } from './aura-noaa-receipt.mjs';
import { createUpcomingEvidence } from './aura-upcoming-evidence.mjs';
import { weatherEvent } from './aura-upcoming-weather.mjs';
import { buildNoaaReceiptAssets } from './build-noaa-receipt-assets.mjs';

const fixture = new URL('../fixtures/aura-board-replay/noaa-sandy-battery-water-level.json', import.meta.url);
const evidenceSha256 = 'e0803d9a35d56954b648c02ea4056c8c8a1f1407e1e3164e5e71715a998ab27d';
const wrongHash = '0'.repeat(64);
const encode = value => new TextEncoder().encode(JSON.stringify(value));

test('the historical receipt preserves the exact NOAA response and rejects changes', async () => {
  const capture = await readFile(fixture);
  const receipt = await createHistoricalNoaaReceipt(capture);
  const result = await verifyNoaaReceipt(encode(receipt));
  assert.equal(result.kind, 'historical');
  assert.equal(result.verdict, 'yes');
  assert.equal(result.displayValue, '4.284 m above MLLW at 01:24 UTC');
  assert.equal(result.evidenceSha256, evidenceSha256);
  assert.deepEqual(Buffer.from(receipt.captureBase64, 'base64'), capture);
  assert.equal(result.closesAt, undefined);
  assert.equal(result.capturedAt, undefined);
  await assert.rejects(verifyNoaaReceipt(encode({ ...receipt, verdict: 'no' })), /does not match the replay/);
  await assert.rejects(verifyNoaaReceipt(encode({ ...receipt, terms: { ...receipt.terms, rule: 'Always Yes' } })), /terms/);
  await assert.rejects(verifyNoaaReceipt(encode({ ...receipt, capturedAt: '2012-10-30T01:54:00Z' })), /Invalid historical/);
  const modified = Buffer.from(capture.toString().replace('4.284', '4.283'));
  await assert.rejects(verifyNoaaReceipt(encode({ ...receipt, captureBase64: modified.toString('base64') })), /SHA-256/);
});

test('forward NOAA receipts keep the original archive and accept a pre-close terms fingerprint', async () => {
  const capture = encode({
    type: 'Feature', id: weatherEvent.sourceUrl,
    properties: {
      station: weatherEvent.ruleData.stationUrl,
      timestamp: weatherEvent.ruleData.sourceTimestamp,
      rawMessage: 'PANC 142053Z 00000KT 10SM BKN120 M05/M07 A2929 RMK AO2 SLP922 T10511069',
    },
  });
  const receipt = await createUpcomingEvidence(weatherEvent, capture, '2026-12-14T21:15:00.000Z');
  const bytes = encode(receipt);
  const verified = await verifyNoaaReceipt(bytes, { expectedTermsSha256: receipt.termsSha256 });
  assert.equal(verified.kind, 'forward');
  assert.equal(verified.verdict, 'no');
  assert.equal(verified.displayValue, '−5.1 °C');
  assert.equal(verified.closesAt, weatherEvent.closesAt);
  assert.equal(noaaReceiptPath(weatherEvent.id), '/api/aura-upcoming-evidence?id=' + weatherEvent.id);
  assert.equal(noaaReceiptPath('https://example.com/'), null);
  await assert.rejects(verifyNoaaReceipt(bytes, { expectedTermsSha256: wrongHash }), /Terms SHA-256/);
  await assert.rejects(verifyNoaaReceipt(encode({ ...receipt, capturedAt: '2026-12-14T21:14:59.999Z' })), /locked collection window/);
});

test('the distributed verifier works offline from an empty directory and fails on a wrong pin', async t => {
  const dir = await mkdtemp(join(tmpdir(), 'aura-receipt-'));
  t.after(() => rm(dir, { recursive: true, force: true }));
  for (const [path, , bytes] of await buildNoaaReceiptAssets()) await writeFile(join(dir, basename(path)), bytes);
  assert.match(await readFile(join(dir, 'verify.mjs'), 'utf8'), /^\/\/ MIT License\n/);
  const receiptPath = 'noaa-sandy-battery-water-level.json';
  const receipt = await verifyNoaaReceipt(await readFile(join(dir, receiptPath)));
  const run = (...args) => spawnSync(process.execPath, ['verify.mjs', ...args], { cwd: dir, encoding: 'utf8' });
  const success = run(receiptPath, '--sha256', receipt.receiptSha256, '--terms-sha256', receipt.termsSha256);
  assert.ifError(success.error);
  assert.equal(success.status, 0, success.stderr);
  assert.deepEqual(JSON.parse(success.stdout), receipt);
  const mismatch = run(receiptPath, '--sha256', wrongHash);
  assert.ifError(mismatch.error);
  assert.equal(mismatch.status, 1);
  assert.match(mismatch.stderr, /Receipt SHA-256/);
  const unpinned = run('https://example.com/receipt.json');
  assert.ifError(unpinned.error);
  assert.equal(unpinned.status, 1);
  assert.match(unpinned.stderr, /Remote receipts require a SHA-256/);
});
