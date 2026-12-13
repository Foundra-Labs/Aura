import assert from 'node:assert/strict';
import { createHash } from 'node:crypto';
import { mkdtemp, readFile, rm } from 'node:fs/promises';
import { tmpdir } from 'node:os';
import { join } from 'node:path';
import { test } from 'node:test';
import {
  fedPickArchiveLimit, fedPickRule, createFedPickManifest, replayFedPick, validateFedPickCaptureTime,
} from './aura-fed-pick.mjs';
import { replaySavedFedPick, saveFedPickCapture } from './capture-aura-fed-pick.mjs';

const observedAt = '2026-12-09T19:02:00.000Z';
const sha256 = bytes => createHash('sha256').update(bytes).digest('hex');
const maintain = 'The Committee decided to maintain the target range for the federal funds rate at 3-3/4 to 4 percent, in support of the Federal Reserve’s dual mandate.';
const lower = 'In support of its goals, the Committee decided to lower the target range for the federal funds rate by 1/4 percentage point to 3-1/2 to 3-3/4 percent.';
const increase = 'In support of its goals, the Committee decided to raise the target range for the federal funds rate to 4 to 4-1/4 percent.';

// This reproduces the relevant parts of the historical Fed template and uses synthetic December text.
function statement(decision = maintain, date = 'December 9, 2026') {
  return `<!doctype html>
<html lang="en">
  <head>
    <meta charset="utf-8">
    <meta property="og:url" content="${fedPickRule.sourceUrl}" />
    <meta name="description" content="The Committee decided to maintain the target range for the federal funds rate at 9 to 10 percent.">
    <title>Federal Reserve Board - Federal Reserve issues FOMC statement</title>
  </head>
  <body>
    <div id="article">
      <div class="heading col-xs-12 col-sm-8 col-md-8">
        <p class="article__time">${date}</p>
        <h3 class="title">Federal Reserve issues FOMC statement</h3>
        <p class="releaseTime">For release at 2:00 p.m. EST
        <ul><li>Share</li></ul>
      </div>
      <div class="col-xs-12 col-sm-8 col-md-8">
        <p>${decision}</p>
        <p>Voting against the monetary policy action was another participant, who preferred to lower the target range for the federal funds rate by 1/4 percentage point at this meeting.</p>
      </div>
    </div>
    <div id="lastUpdate" class="lastUpdate">Last Update: December 9, 2026</div>
  </body>
</html>`;
}

test('captures only the pinned Fed URL and replays the saved original bytes offline', async t => {
  const root = await mkdtemp(join(tmpdir(), 'aura-fed-pick-'));
  t.after(() => rm(root, { recursive: true, force: true }));
  const capture = join(root, 'capture');
  const original = Buffer.from(statement(lower));
  const manifest = await saveFedPickCapture(capture, {
    now: () => new Date(observedAt),
    fetcher: async (url, options) => {
      assert.equal(url, fedPickRule.sourceUrl);
      assert.equal(options.redirect, 'manual');
      return new Response(original, { headers: { 'Content-Type': 'text/html' } });
    },
  });
  assert.deepEqual(await readFile(join(capture, 'source.html')), original);
  assert.equal(manifest.observation.sha256, sha256(original));
  assert.equal((await replaySavedFedPick(capture)).outcome, 'yes');
});

test('replays an official-style Committee range in exact integer basis points with a strict upper threshold', async () => {
  for (const [decision, lowerBasisPoints, upperBasisPoints, outcome, displayValue] of [
    [maintain, 375, 400, 'no', '4.00%'],
    [lower, 350, 375, 'yes', '3.75%'],
    [increase, 400, 425, 'no', '4.25%'],
    [lower.replace('3-1/2 to 3-3/4', '3.49 to 3.99'), 349, 399, 'yes', '3.99%'],
    [lower.replace('3-1/2 to 3-3/4', '0 to 1/4'), 0, 25, 'yes', '0.25%'],
    [lower.replace('3-1/2 to 3-3/4', '3&#8211;1/2&nbsp;to 3–3/4'), 350, 375, 'yes', '3.75%'],
  ]) {
    const bytes = Buffer.from(statement(decision));
    const manifest = await createFedPickManifest(bytes, observedAt);
    assert.deepEqual(manifest.rule, fedPickRule);
    assert.equal(manifest.publisher.vintage, 'statement-as-observed');
    assert.equal(manifest.observation.timeKind, 'collector-clock-unattested');
    assert.equal(manifest.observation.byteLength, bytes.byteLength);
    assert.deepEqual(await replayFedPick(Uint8Array.from(bytes).buffer, JSON.parse(JSON.stringify(manifest))), {
      sourceId: 'federal-reserve-fomc', recordId: '2026-12-09', releaseId: 'monetary20261209a',
      lowerBasisPoints, upperBasisPoints, observedValue: upperBasisPoints, outcome, displayValue,
      sha256: sha256(bytes), observedAt,
    });
  }
});

test('accepts exactly the padded and unpadded date of the pinned edition', async () => {
  for (const spelling of ['December 9, 2026', 'December 09, 2026']) {
    const bytes = Buffer.from(statement(lower, spelling));
    const manifest = await createFedPickManifest(bytes, observedAt);
    assert.equal(manifest.observation.sha256, sha256(bytes));
    assert.equal((await replayFedPick(bytes, manifest)).outcome, 'yes');
  }
  for (const wrong of ['December 08, 2026', 'December 009, 2026', 'December 09, 2025', 'November 09, 2026']) {
    await assert.rejects(createFedPickManifest(Buffer.from(statement(lower, wrong)), observedAt), /release date/);
  }
});

test('requires the exact Fed statement archive, date, time, headline and complete structure', async () => {
  const original = statement();
  for (const [from, to, error] of [
    ['www.federalreserve.gov', 'fed.example.invalid', /publisher URL/],
    ['<p class="article__time">', '<p class="other">', /statement date/],
    ['monetary20261209a.htm', 'monetary20261209a1.htm', /publisher URL/],
    ['monetary20261209a.htm', 'monetary20261208a.htm', /publisher URL/],
    ['Federal Reserve issues FOMC statement</title>', 'Minutes of the Federal Open Market Committee</title>', /statement title/],
    ['Federal Reserve issues FOMC statement</h3>', 'Federal Reserve issues FOMC implementation note</h3>', /statement heading/],
    ['December 9, 2026</p>', 'December 8, 2026</p>', /release date/],
    ['2:00 p.m. EST', '2:00 p.m. EDT', /release time/],
    ['2:00 p.m. EST', '2:30 p.m. EST', /release time/],
    ['<p class="releaseTime">', '<p class="releaseTime">For release at 2:00 p.m. EST</p><p class="releaseTime">', /exactly one FOMC statement release time/],
    ['id="article"', 'id="other"', /statement article/],
    ['id="lastUpdate"', 'id="other"', /statement footer/],
    ['</html>', '', /complete FOMC statement HTML/],
  ]) {
    await assert.rejects(createFedPickManifest(Buffer.from(original.replace(from, to)), observedAt), error);
  }
  await assert.rejects(createFedPickManifest(new Uint8Array(), observedAt), /bounded FOMC statement/);
  await assert.rejects(createFedPickManifest(new Uint8Array(fedPickArchiveLimit + 1), observedAt), /bounded FOMC statement/);
});

test('ignores metadata, dissent, comments and inert content, but rejects absent or competing decisions', async () => {
  const original = statement();
  const hidden = `<!-- <p>${lower}</p> --><script>const fallback = '<p>${lower}</p>';</script><template><p>${lower}</p></template>`;
  const withHidden = Buffer.from(original.replace(`<p>${maintain}</p>`, `<p>${maintain}</p>${hidden}`));
  assert.equal((await replayFedPick(withHidden, await createFedPickManifest(withHidden, observedAt))).outcome, 'no');

  for (const decision of [
    'Committee members discussed around 3-3/4 to 4 percent.',
    'The Committee decided to continue monitoring developments.',
    `</p>${hidden}<p>Economic activity expanded.`,
    `${maintain}</p><p>${lower}`,
    `${maintain} ${lower}`,
  ]) {
    await assert.rejects(createFedPickManifest(Buffer.from(statement(decision)), observedAt), /exactly one FOMC Committee target-range decision/);
  }
  for (const rate of ['4 to 3-3/4', '4 to 4', '3-1/8 to 4', '3-5/4 to 4', '3.123 to 4', '3-1/4 or 4']) {
    const bytes = Buffer.from(statement(maintain.replace('3-3/4 to 4', rate)));
    await assert.rejects(createFedPickManifest(bytes, observedAt), /FOMC (?:target|Committee decision)/);
  }
});

test('the evidence pins all rule fields, the publisher notice and the whole original statement SHA-256', async () => {
  const bytes = Buffer.from(statement());
  const manifest = await createFedPickManifest(bytes, observedAt);
  for (const [object, field, value] of [
    ['rule', 'thresholdBasisPoints', 401],
    ['rule', 'comparison', 'lte'],
    ['rule', 'scheduledAt', '2026-12-09T18:30:00Z'],
    ['rule', 'captureThrough', '2026-12-09T22:00:00Z'],
    ['rule', 'extra', 'ignored'],
    ['publisher', 'vintage', 'original'],
    ['publisher', 'releaseTime', '2:00 p.m. EDT'],
    ['observation', 'timeKind', 'issuer-attested'],
    ['observation', 'file', 'other.html'],
  ]) {
    const tampered = structuredClone(manifest);
    tampered[object][field] = value;
    await assert.rejects(replayFedPick(bytes, tampered), /manifest does not match/);
  }
  const tamperedBody = Buffer.from(statement().replace('monetary policy action was', 'monetary policy action is '));
  assert.equal(tamperedBody.byteLength, bytes.byteLength);
  await assert.rejects(replayFedPick(tamperedBody, manifest), /byte length and SHA-256/);
  await assert.rejects(replayFedPick(bytes, {
    ...manifest, observation: { ...manifest.observation, byteLength: bytes.byteLength + 1 },
  }), /byte length and SHA-256/);
});

test('the observation window includes its exact endpoints and normalizes only valid UTC observations', async () => {
  assert.equal(validateFedPickCaptureTime(fedPickRule.scheduledAt), '2026-12-09T19:00:00.000Z');
  assert.equal(validateFedPickCaptureTime(fedPickRule.captureThrough), '2026-12-09T21:30:00.000Z');
  const bytes = Buffer.from(statement());
  const manifest = await createFedPickManifest(bytes, fedPickRule.captureThrough);
  for (const time of ['2026-12-09T18:59:59.999Z', '2026-12-09T21:30:00.001Z']) {
    await assert.rejects(createFedPickManifest(bytes, time), /outside the published window/);
    const changed = { ...manifest, observation: { ...manifest.observation, observedAt: time } };
    await assert.rejects(replayFedPick(bytes, changed), /outside the published window/);
  }
  for (const time of ['2026-12-09T14:00:00-05:00', '2026-11-31T19:00:00Z', '2026-12-09T24:00:00Z', '2026-12-09']) {
    assert.throws(() => validateFedPickCaptureTime(time), /ISO UTC timestamp/);
  }
});
