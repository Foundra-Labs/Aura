import assert from 'node:assert/strict';
import { createHash } from 'node:crypto';
import { mkdtemp, readFile, rm } from 'node:fs/promises';
import { tmpdir } from 'node:os';
import { join } from 'node:path';
import { test } from 'node:test';
import { gunzipSync } from 'node:zlib';
import { captureOfficialSource, saveOfficialSourceCapture } from './capture-official-source.mjs';
import { blsCpiExample } from './official-bls-cpi.mjs';
import { nyFedSofrExample } from './official-nyfed-sofr.mjs';

const blsEdition = {
  sourceId: blsCpiExample.sourceId,
  recordId: blsCpiExample.recordId,
  releaseDate: blsCpiExample.releaseDate,
  releaseId: blsCpiExample.releaseId,
};
const nyFedEdition = { sourceId: nyFedSofrExample.sourceId, recordId: nyFedSofrExample.recordId };
const blsBytes = gunzipSync(await readFile(new URL('./bls-cpi-2024-12.html.gz', import.meta.url)));
const nyFedBytes = await readFile(new URL('./nyfed-sofr-2025-01-02.json', import.meta.url));
const blsType = 'text/html';
const nyFedType = 'application/json';
const now = () => new Date('2026-12-07T23:59:00.000Z');
const typedResponse = (body, type, status = 200) => new Response(body, {
  status, headers: { 'content-type': `${type}; charset=utf-8` },
});
const sha256 = bytes => createHash('sha256').update(bytes).digest('hex');

function captureBls(edition = blsEdition, bytes = blsBytes) {
  return captureOfficialSource(edition, { fetcher: async () => typedResponse(bytes, blsType), now });
}

function changeNyFed(change) {
  const document = JSON.parse(nyFedBytes);
  change(document);
  return Buffer.from(`${JSON.stringify(document)}\n`);
}

function captureNyFed(bytes) {
  return captureOfficialSource(nyFedEdition, { fetcher: async () => typedResponse(bytes, nyFedType), now });
}

test('captures official historical fixture bytes without re-encoding or asserting a first edition', async () => {
  for (const [edition, original, type, url, vintage, revisionIndicator] of [
    [blsEdition, blsBytes, blsType, blsCpiExample.sourceUrl, 'archive-as-observed', null],
    [nyFedEdition, nyFedBytes, nyFedType, 'https://markets.newyorkfed.org/api/rates/secured/sofr/search.json?startDate=2025-01-02&endDate=2025-01-02&type=rate', 'api-as-observed', ''],
  ]) {
    const { bytes, manifest } = await captureOfficialSource(edition, {
      now,
      fetcher: async (target, options) => {
        assert.equal(target, url);
        assert.equal(options.redirect, 'manual');
        assert.equal(options.headers.accept, type);
        assert.ok(options.signal instanceof AbortSignal);
        return typedResponse(original, type);
      },
    });
    assert.deepEqual(bytes, original);
    assert.equal(manifest.sourceUrl, url);
    assert.equal(manifest.recordId, edition.recordId);
    assert.equal(manifest.publisher.vintage, vintage);
    assert.equal(manifest.publisher.revisionIndicator, revisionIndicator);
    assert.equal(manifest.observation.observedAt, now().toISOString());
    assert.equal(manifest.observation.byteLength, original.byteLength);
    assert.equal(manifest.observation.sha256, sha256(original));
  }
});

test('rejects malformed or mismatched BLS month, publisher date and identifier', async () => {
  await assert.rejects(captureBls({ ...blsEdition, recordId: '2024-13' }), /calendar date/);
  await assert.rejects(captureBls({ ...blsEdition, recordId: '2024-11' }), /reference month/);
  await assert.rejects(captureBls({ ...blsEdition, releaseDate: '2025-02-29' }), /calendar date/);
  await assert.rejects(captureBls({ ...blsEdition, releaseDate: '2025-01-16' }), /release date/);
  await assert.rejects(captureBls({ ...blsEdition, releaseId: '25-0021' }), /release ID/);
  await assert.rejects(captureBls({ ...blsEdition, releaseId: 'USDL-25-0022' }), /identifier/);
  await assert.rejects(captureBls(blsEdition, Buffer.from('<title>Other document</title>')), /reference month/);
});

test('requires a single NY Fed SOFR record with the exact identity, units and revision flag', async () => {
  await assert.rejects(captureNyFed(Buffer.from('{')), /JSON/);
  await assert.rejects(captureNyFed(changeNyFed(result => { result.refRates = []; })), /exactly one/);
  await assert.rejects(captureNyFed(changeNyFed(result => { result.refRates.push(result.refRates[0]); })), /exactly one/);
  for (const [field, value, error] of [
    ['effectiveDate', '2025-01-03', /effective date/],
    ['type', 'SOFR30DAYAVG', /rate type/],
    ['percentRate', '4.40%', /basis points/],
    ['percentRate', 0.044, /basis points/],
    ['revisionIndicator', 'unknown', /revision indicator/],
  ]) {
    await assert.rejects(captureNyFed(changeNyFed(result => { result.refRates[0][field] = value; })), error);
  }
});

test('rejects URL inputs, upstream errors, redirects, wrong media types and oversized bodies', async () => {
  const noFetch = async () => { assert.fail('Unexpected fetch'); };
  await assert.rejects(captureOfficialSource({ ...nyFedEdition, sourceId: 'https://example.com' }, { fetcher: noFetch }), /Choose/);
  await assert.rejects(captureOfficialSource({ ...nyFedEdition, recordId: '2025-01-02&type=volume' }, { fetcher: noFetch }), /calendar date/);
  for (const response of [typedResponse(nyFedBytes, nyFedType, 503),
    Response.redirect('https://example.com'), typedResponse(nyFedBytes, blsType)]) {
    await assert.rejects(captureOfficialSource(nyFedEdition, { fetcher: async () => response }), /Unexpected official source response/);
  }
  await assert.rejects(captureNyFed(Buffer.alloc(16 * 1024 + 1)), /byte limit/);
});

test('saves a revision to a new directory without overwriting an earlier capture', async t => {
  const root = await mkdtemp(join(tmpdir(), 'aura-official-capture-'));
  t.after(() => rm(root, { recursive: true, force: true }));
  const originalDir = join(root, 'original');
  const revisedDir = join(root, 'revised');
  const revisedBytes = changeNyFed(result => {
    result.refRates[0].percentRate = 4.43;
    result.refRates[0].revisionIndicator = 'Y';
  });
  const original = { fetcher: async () => typedResponse(nyFedBytes, nyFedType), now };
  const revised = { fetcher: async () => typedResponse(revisedBytes, nyFedType), now };
  await saveOfficialSourceCapture(nyFedEdition, originalDir, original);
  await assert.rejects(saveOfficialSourceCapture(nyFedEdition, originalDir, revised), { code: 'EEXIST' });
  const manifest = await saveOfficialSourceCapture(nyFedEdition, revisedDir, revised);
  assert.equal(manifest.publisher.revisionIndicator, 'Y');
  assert.equal(manifest.observation.sha256, sha256(revisedBytes));
  assert.deepEqual(await readFile(join(originalDir, 'source.json')), nyFedBytes);
  assert.deepEqual(await readFile(join(revisedDir, 'source.json')), revisedBytes);
  assert.deepEqual(JSON.parse(await readFile(join(revisedDir, 'manifest.json'))), manifest);
});
