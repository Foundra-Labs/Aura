import assert from 'node:assert/strict';
import { test } from 'node:test';
import { createUpcomingEvidence, readUpcomingBytes, replayUpcomingEvidence, upcomingTermsSha256 } from './aura-upcoming-evidence.mjs';
import { serveUpcomingEvidence, upcomingEvidencePath } from './aura-upcoming-evidence-route.mjs';
import { upcomingEvents } from './aura-upcoming-events.mjs';

const encode = value => new TextEncoder().encode(value);
const [sports] = upcomingEvents;
const opens = Date.parse(sports.resolvesAfter);
const fakeEvent = {
  ...sports,
  replay(bytes) {
    const text = new TextDecoder().decode(bytes);
    if (text === 'pending') return null;
    return { verdict: text === '2–0' ? 'yes' : 'no', displayValue: text };
  },
};
const request = (query, method = 'GET') => new Request(`https://aura.example${upcomingEvidencePath}?${query}`, { method });
const sportsQuery = `id=${sports.id}`;

test('all published terms are unique and pin the collection window and parser version', async () => {
  assert.equal(new Set(upcomingEvents.map(event => event.id)).size, upcomingEvents.length);
  const hashes = await Promise.all(upcomingEvents.map(async event => {
    assert.match(event.id, /^[a-z0-9-]+$/);
    assert.equal(new URL(event.sourceUrl).protocol, 'https:');
    assert.ok(Date.parse(event.closesAt) < Date.parse(event.resolvesAfter));
    assert.ok(Date.parse(event.resolvesAfter) < Date.parse(event.captureThrough));
    assert.ok(event.ruleData.version || event.ruleData.parser || event.ruleData.parserVersion);
    return upcomingTermsSha256(event);
  }));
  assert.equal(new Set(hashes).size, upcomingEvents.length);
  assert.notEqual(await upcomingTermsSha256({ ...sports, rule: sports.rule + ' extra term' }), hashes[0]);
});

test('replay verifies exact terms and bytes and derives the verdict again', async () => {
  const capturedAt = new Date(opens).toISOString();
  const bundle = await createUpcomingEvidence(fakeEvent, encode('2–0'), capturedAt);
  assert.deepEqual(await replayUpcomingEvidence(fakeEvent, JSON.parse(JSON.stringify(bundle))), {
    verdict: 'yes', displayValue: '2–0', capturedAt, evidenceSha256: bundle.evidenceSha256,
  });
  for (const artifact of [
    { ...bundle, verdict: 'no' },
    { ...bundle, captureBase64: 'MC0w' },
    { ...bundle, terms: { ...bundle.terms, sourceUrl: 'https://another.example/public' } },
    { ...bundle, capturedAt: new Date(opens - 1).toISOString() },
  ]) {
    await assert.rejects(() => replayUpcomingEvidence(fakeEvent, artifact));
  }
  await assert.rejects(() => createUpcomingEvidence(fakeEvent, encode('2–0'), new Date(opens - 1).toISOString()));
  await assert.rejects(() => createUpcomingEvidence(fakeEvent, encode('2–0'),
    new Date(Date.parse(fakeEvent.captureThrough) + 1).toISOString()));
  assert.equal(await createUpcomingEvidence(fakeEvent, encode('pending'), capturedAt), null);
});

test('the evidence endpoint rejects arbitrary IDs and keeps archives hidden before the release time', async () => {
  const requestArchive = () => assert.fail('Must not contact the archive before validation and finality.');
  for (const [input, status] of [
    [request('id=../../private'), 404],
    [request(sportsQuery + '&id=' + sports.id), 404],
    [request(sportsQuery, 'POST'), 405],
    [request(sportsQuery), 404],
  ]) {
    const response = await serveUpcomingEvidence(input, { requestArchive, now: opens - 1 });
    assert.equal(response.status, status);
  }
});

test('a late valid archive is downloadable, and an absent archive never supplies a verdict', async () => {
  const checked = await createUpcomingEvidence(fakeEvent, encode('2–0'), new Date(opens).toISOString());
  const reply = await serveUpcomingEvidence(request(sportsQuery), {
    now: opens,
    requestArchive: async (url, options) => {
      assert.equal(url, `https://raw.githubusercontent.com/Foundra-Labs/Aura/aura-event-evidence/evidence/${sports.id}.json`);
      assert.equal(options.redirect, 'error');
      return Response.json(checked);
    },
  });
  assert.equal(reply.status, 200);
  assert.match(reply.headers.get('content-disposition'), /^attachment;/);
  assert.deepEqual(await reply.json(), checked);
  const missing = async () => new Response(null, { status: 404 });
  assert.deepEqual(await (await serveUpcomingEvidence(request(sportsQuery), { now: opens, requestArchive: missing })).json(),
    { status: 'awaiting_capture' });
  const expired = Date.parse(sports.captureThrough) + 1;
  assert.deepEqual(await (await serveUpcomingEvidence(request(sportsQuery), { now: expired, requestArchive: missing })).json(),
    { status: 'unresolved' });
});

test('the bounded reader rejects both declared and streamed oversized records', async () => {
  await assert.rejects(() => readUpcomingBytes(new Response('1234', { headers: { 'Content-Length': '4' } }), 3));
  await assert.rejects(() => readUpcomingBytes(new Response('1234'), 3));
  assert.deepEqual(await readUpcomingBytes(new Response('123'), 3), encode('123'));
});
