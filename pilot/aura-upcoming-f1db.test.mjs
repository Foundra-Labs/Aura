import assert from 'node:assert/strict';
import test from 'node:test';
import { captureF1dbEvidence, formulaOneEvents } from './aura-f1db-events.mjs';
import { createUpcomingEvidence } from './aura-upcoming-evidence.mjs';

const [bahrain, saudi, australia] = formulaOneEvents;
const api = 'https://api.github.com/repos/f1db/f1db';
const commit = 'b'.repeat(40);
const tagObject = 'a'.repeat(40);
const tag = 'v2027.1.0';
const sourcePath = `https://raw.githubusercontent.com/f1db/f1db/${commit}/src/data/seasons/2027/races/01-bahrain/`;
const encoder = new TextEncoder();
const decoder = new TextDecoder();
const release = { tag_name: tag, draft: false, prerelease: false, published_at: '2027-03-14T17:00:00Z',
  html_url: 'https://github.com/f1db/f1db/releases/tag/' + tag };
const race = ['id: 1173', 'round: 1', 'date: 2027-03-14', 'grandPrixId: bahrain', 'circuitId: bahrain', 'laps: 57'].join('\n');
const rows = (winner = 'ferrari', total = 22, duplicate = false) => Array.from({ length: total }, (_, index) => [
  `- position: ${duplicate && index === 1 ? 1 : index + 1}`,
  `  driverId: driver-${index + 1}`,
  `  constructorId: ${index === 0 ? winner : 'mclaren'}`,
  '  laps: 57',
  '  time: "1:27:36.635"',
].join('\n')).join('\n');

function fixtures({ releaseRecord = release, schedule = race, finalRows = rows(), grid = rows(), annotated = true } = {}) {
  const byUrl = new Map([
    [bahrain.sourceUrl, releaseRecord],
    [api + '/git/ref/tags/' + tag, {
      ref: 'refs/tags/' + tag, object: annotated ? { type: 'tag', sha: tagObject } : { type: 'commit', sha: commit },
    }],
    [api + '/git/tags/' + tagObject, { tag, sha: tagObject, object: { type: 'commit', sha: commit } }],
    [sourcePath + 'race.yml', schedule],
    [sourcePath + 'starting-grid-positions.yml', grid],
    [sourcePath + 'race-results.yml', finalRows],
  ]);
  const calls = [];
  return { calls, fetcher: async (url, options) => {
    assert.equal(options.redirect, 'error');
    assert.equal(options.credentials, 'omit');
    assert.ok(options.signal instanceof AbortSignal);
    calls.push(url);
    const raw = byUrl.get(url);
    if (raw == null) return new Response(null, { status: 404 });
    return new Response(typeof raw === 'string' ? raw : JSON.stringify(raw));
  } };
}

test('three exact licensed schedule pins close before the local race days including Melbourne DST', () => {
  assert.deepEqual(formulaOneEvents.map(event => event.ruleData.raceId), [1173, 1174, 1175]);
  assert.deepEqual(formulaOneEvents.map(event => event.ruleData.date), ['2027-03-14', '2027-03-21', '2027-04-04']);
  assert.deepEqual(formulaOneEvents.map(event => event.closesAt), [
    '2027-03-13T20:30:00Z', '2027-03-20T20:30:00Z', '2027-04-03T12:30:00Z',
  ]);
  assert.equal(australia.resolvesAfter, '2027-04-04T14:00:00Z');
  for (const event of [bahrain, saudi, australia]) {
    assert.equal(event.ruleData.sourceLicense, 'CC-BY-4.0');
    assert.equal(event.ruleData.sourceAttribution, 'F1DB contributors');
    assert.match(event.ruleData.scheduleSnapshotUrl, /\/be0925ba638aae1cf02879948f8c54029ee67043\//u);
    assert.match(event.ruleData.scheduleSha256, /^[a-f0-9]{64}$/u);
  }
});

test('capture uses one release commit and replays full qualifying identity and race classification', async () => {
  const { calls, fetcher } = fixtures();
  const bytes = await captureF1dbEvidence(bahrain, fetcher);
  assert.deepEqual(calls, [
    bahrain.sourceUrl, api + '/git/ref/tags/' + tag, api + '/git/tags/' + tagObject,
    sourcePath + 'race.yml', sourcePath + 'starting-grid-positions.yml', sourcePath + 'race-results.yml',
  ]);
  assert.deepEqual(bahrain.replay(bytes), { verdict: 'yes', displayValue: 'Driver 1 won for Ferrari' });
  const no = fixtures({ finalRows: rows('mclaren'), grid: rows('mclaren'), annotated: false });
  const other = await captureF1dbEvidence(bahrain, no.fetcher);
  assert.deepEqual(bahrain.replay(other), { verdict: 'no', displayValue: 'Driver 1 won for McLaren' });
  assert.equal(no.calls.length, 5);
});

test('missing, moved, canceled, incomplete, and pre-race editions leave the event unresolved', async () => {
  for (const patch of [
    { finalRows: null },
    { schedule: race.replace('2027-03-14', '2027-03-15') },
    { schedule: race + '\ncancelled: true' },
    { finalRows: rows('ferrari', 1) },
    { finalRows: rows('ferrari', 21) },
    { finalRows: rows().replace('time: "1:27:36.635"', 'time: "1:27:36.635') },
    { grid: rows('mclaren') },
    { releaseRecord: { ...release, published_at: '2027-03-13T19:00:00Z' } },
  ]) {
    assert.equal(await captureF1dbEvidence(bahrain, fixtures(patch).fetcher), null);
  }
});

test('duplicate classified positions, wrong commit and over-limit capture are rejected', async () => {
  await assert.rejects(captureF1dbEvidence(bahrain, fixtures({ finalRows: rows('ferrari', 22, true) }).fetcher), /Ambiguous/);
  await assert.rejects(captureF1dbEvidence({ ...bahrain }, fixtures().fetcher), /canonical/);
  const valid = await captureF1dbEvidence(bahrain, fixtures().fetcher);
  const altered = { ...JSON.parse(decoder.decode(valid)), commit: 'c'.repeat(40) };
  assert.throws(() => bahrain.replay(encoder.encode(JSON.stringify(altered))), /pinned by the published tag/);
  assert.throws(() => bahrain.replay(new Uint8Array(400 * 1024 + 1)), /bounded/);
});

test('F1DB reads complete HTTP responses and keeps the archive inside the edition timeline', async () => {
  await assert.rejects(captureF1dbEvidence(bahrain, async () =>
    new Response(JSON.stringify(release), { status: 206 })), /HTTP 206/);
  const postdated = { ...release, published_at: '2027-03-14T21:00:01Z' };
  const bytes = await captureF1dbEvidence(bahrain, fixtures({ releaseRecord: postdated }).fetcher);
  assert.equal(await createUpcomingEvidence(bahrain, bytes, '2027-03-14T21:00:00.000Z'), null);
  assert.equal((await createUpcomingEvidence(bahrain, bytes, '2027-03-14T21:00:01.000Z')).verdict, 'yes');
});
