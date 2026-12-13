import assert from 'node:assert/strict';
import { spawnSync } from 'node:child_process';
import { createHash } from 'node:crypto';
import { mkdtemp, open, readFile, rm, writeFile } from 'node:fs/promises';
import { tmpdir } from 'node:os';
import { join } from 'node:path';
import { test } from 'node:test';
import { fileURLToPath } from 'node:url';
import {
  cpiPickArchiveLimit, cpiPickRule, createCpiPickManifest, replayCpiPick, validateCpiPickCaptureTime,
} from './aura-cpi-pick.mjs';
import { captureCpiPick, replaySavedCpiPick, saveCpiPickCapture } from './capture-aura-cpi-pick.mjs';

const observedAt = '2026-12-10T14:01:00.000Z';
const captureClock = () => new Date(observedAt);
const sha256 = bytes => createHash('sha256').update(bytes).digest('hex');
const noFetch = async () => assert.fail('The test must not contact the publisher.');

// Synthetic November 2026 bytes avoid depending on or claiming an actual future CPI release.
function headlineRow(rate) {
  return `<tr>
    <th id="cpipress1.r.1"><p class="sub0">All items</p></th>
    <td headers="cpipress1.r.1 cpipress1.h.1.6 cpipress1.h.2.6"><span class="datavalue">${rate}</span></td>
    <td headers="cpipress1.r.1 cpipress1.h.1.6 cpipress1.h.2.7"><span class="datavalue">9.9</span></td>
  </tr>`;
}

function archive(rate = '3.0') {
  return Buffer.from(`<!doctype html><html><head>
    <title>Consumer Price Index News Release - 2026 M11 Results</title>
    </head><body><pre>
    Transmission of material in this release is embargoed until
    8:30 a.m. (ET) Thursday, December 10, 2026    USDL-26-9999
    </pre>
    <table id="cpipress1">
      <caption><span class="tableTitle">Table 1. Consumer Price Index for All Urban Consumers (CPI-U): U.S. city average, by expenditure category, November 2026</span></caption>
      <tr><th id="cpipress1.h.1.6">Unadjusted percent change</th></tr>
      <tr><th headers="cpipress1.h.1.6" id="cpipress1.h.2.6">Nov.<br />2025-<br />Nov.<br />2026</th></tr>
      ${headlineRow(rate)}
    </table></body></html>`);
}

function htmlResponse(bytes = archive(), status = 200) {
  return new Response(bytes, { status, headers: { 'content-type': 'text/html; charset=utf-8' } });
}

test('replays the exact CPI field with inclusive integer-tenths threshold semantics', async () => {
  for (const [rate, outcome, observedValue, displayValue] of [
    ['3.0', 'yes', 30, '3.0%'],
    ['3.1', 'yes', 31, '3.1%'],
    ['2.9', 'no', 29, '2.9%'],
    ['-0.1', 'no', -1, '-0.1%'],
    ['-', 'unresolved', null, null],
    ['', 'unresolved', null, null],
  ]) {
    const bytes = archive(rate);
    const manifest = await createCpiPickManifest(bytes, observedAt);
    assert.equal(manifest.publisher.vintage, 'archive-as-observed');
    assert.deepEqual(manifest.rule, cpiPickRule);
    assert.equal(manifest.observation.timeKind, 'collector-clock-unattested');
    assert.equal(manifest.observation.byteLength, bytes.byteLength);
    assert.deepEqual(await replayCpiPick(Uint8Array.from(bytes).buffer, manifest), {
      sourceId: 'bls-cpi', recordId: '2026-11', releaseId: 'USDL-26-9999',
      outcome, observedValue, displayValue, sha256: sha256(bytes), observedAt,
    });
  }
});

test('requires the named publisher edition and unique Table 1 headline and column', async () => {
  const original = archive().toString();
  for (const [from, to, error] of [
    ['2026 M11 Results', '2026 M10 Results', /release month/],
    ['category, November 2026', 'category, October 2026', /reference period/],
    ['Thursday, December 10, 2026', 'Friday, December 11, 2026', /release date/],
    ['USDL-26-9999', 'USDL-25-9999', /release date or identifier/],
    ['8:30 a.m. (ET)', '9:30 a.m. (ET)', /publisher embargo time/],
    ['Unadjusted percent change', 'Seasonally adjusted percent change', /percent-change column/],
    ['Nov.<br />2025', 'Oct.<br />2025', /percent-change column/],
    [headlineRow('3.0'), headlineRow('3.0') + headlineRow('3.0'), /exactly one BLS All items row/],
    [headlineRow('3.0'), headlineRow('3.00'), /headline precision/],
  ]) {
    assert.ok(original.includes(from));
    await assert.rejects(createCpiPickManifest(Buffer.from(original.replace(from, to)), observedAt), error);
  }
});

test('checks the manifest, raw SHA-256 and inclusive observed-time window before replay', async () => {
  const bytes = archive();
  const manifest = await createCpiPickManifest(bytes, observedAt);
  await assert.rejects(replayCpiPick(archive('3.1'), manifest), /SHA-256/);
  await assert.rejects(replayCpiPick(bytes, { ...manifest, releaseId: 'USDL-26-0001' }), /release date or identifier/);
  await assert.rejects(replayCpiPick(bytes, { ...manifest, recordId: '2026-10' }), /manifest/);
  await assert.rejects(replayCpiPick(bytes, { ...manifest, sourceUrl: 'https://www.bls.gov/other.htm' }), /manifest/);
  for (const [field, value] of [
    ['thresholdTenths', 29], ['captureThrough', '2026-12-10T17:00:00Z'], ['comparison', 'gt'],
  ]) {
    await assert.rejects(replayCpiPick(bytes, { ...manifest, rule: { ...manifest.rule, [field]: value } }), /manifest/);
  }
  await assert.rejects(replayCpiPick(bytes, {
    ...manifest, observation: { ...manifest.observation, timeKind: 'publisher-attested' },
  }), /manifest/);

  for (const instant of [cpiPickRule.scheduledAt, cpiPickRule.captureThrough]) {
    const atBoundary = await createCpiPickManifest(bytes, instant);
    assert.equal((await replayCpiPick(bytes, atBoundary)).outcome, 'yes');
  }
  for (const instant of ['2026-12-10T13:29:59.999Z', '2026-12-10T16:00:00.001Z']) {
    await assert.rejects(createCpiPickManifest(bytes, instant), /outside the published window/);
    await assert.rejects(replayCpiPick(bytes, {
      ...manifest, observation: { ...manifest.observation, observedAt: instant },
    }), /outside the published window/);
  }
  assert.throws(() => validateCpiPickCaptureTime('2026-11-31T13:30:00Z'), /ISO UTC/);
});

test('offline cases never request an early, late, redirected, incorrect or large archive', async () => {
  for (const time of ['2026-12-10T13:29:59Z', '2026-12-10T16:00:01Z']) {
    await assert.rejects(captureCpiPick({ fetcher: noFetch, now: () => new Date(time) }), /outside the published window/);
  }
  for (const fakeResponse of [
    Response.redirect('https://www.bls.gov/elsewhere'),
    new Response('{}', { headers: { 'content-type': 'application/json' } }),
    htmlResponse(archive(), 503),
  ]) {
    await assert.rejects(captureCpiPick({ fetcher: async () => fakeResponse, now: captureClock }), /Unexpected BLS CPI archive response/);
  }
  const wrongUrl = htmlResponse();
  Object.defineProperty(wrongUrl, 'url', { value: 'https://www.bls.gov/other.htm' });
  await assert.rejects(captureCpiPick({ fetcher: async () => wrongUrl, now: captureClock }), /Unexpected BLS CPI archive response/);
  await assert.rejects(captureCpiPick({
    fetcher: async () => htmlResponse(Buffer.alloc(cpiPickArchiveLimit + 1)), now: captureClock,
  }), /byte limit/);
  const clockReadings = [captureClock(), new Date('2026-12-10T16:00:00.001Z')];
  await assert.rejects(captureCpiPick({ fetcher: async () => htmlResponse(), now: () => clockReadings.shift() }),
    /outside the published window/);
});

test('saves original response bytes and supports replaying the saved pair without network', async t => {
  const root = await mkdtemp(join(tmpdir(), 'aura-cpi-pick-'));
  t.after(() => rm(root, { recursive: true, force: true }));
  const directory = join(root, 'capture');
  const bytes = archive();
  const manifest = await saveCpiPickCapture(directory, {
    now: captureClock,
    fetcher: async (url, options) => {
      assert.equal(url, 'https://www.bls.gov/news.release/archives/cpi_12102026.htm');
      assert.equal(options.redirect, 'manual');
      assert.equal(options.headers.accept, 'text/html');
      assert.equal(options.headers['accept-encoding'], 'identity');
      assert.ok(options.signal instanceof AbortSignal);
      return htmlResponse(bytes);
    },
  });
  assert.deepEqual(await readFile(join(directory, 'source.html')), bytes);
  assert.deepEqual(JSON.parse(await readFile(join(directory, 'manifest.json'), 'utf8')), manifest);
  await assert.rejects(saveCpiPickCapture(directory, { fetcher: noFetch, now: captureClock }), { code: 'EEXIST' });
  const replay = await replaySavedCpiPick(directory);
  assert.equal(replay.outcome, 'yes');
  const script = fileURLToPath(new URL('./capture-aura-cpi-pick.mjs', import.meta.url));
  const outputPath = join(root, 'replay.json');
  const output = await open(outputPath, 'wx');
  try {
    const child = spawnSync(process.execPath, [script, '--replay', directory], {
      stdio: ['ignore', output.fd, 'inherit'],
    });
    if (child.error) throw child.error;
    assert.equal(child.status, 0);
  } finally {
    await output.close();
  }
  assert.deepEqual(JSON.parse(await readFile(outputPath, 'utf8')), replay);

  const oversized = join(root, 'oversized');
  await saveCpiPickCapture(oversized, { fetcher: async () => htmlResponse(), now: captureClock });
  await rm(join(oversized, 'manifest.json'));
  await writeFile(join(oversized, 'manifest.json'), Buffer.alloc(8 * 1024 + 1));
  await assert.rejects(replaySavedCpiPick(oversized), /byte limit/);
});
