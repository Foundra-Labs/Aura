import assert from 'node:assert/strict';
import { test } from 'node:test';
import { collectableUpcomingEvents, findUpcomingEvent, upcomingPickEvents } from './aura-upcoming-events.mjs';
import { serveUpcomingEvidence, serveUpcomingFeed, upcomingEvidencePath, upcomingFeedPath } from './aura-upcoming-evidence-route.mjs';
import { createUpcomingEvidence, upcomingTermsSha256 } from './aura-upcoming-evidence.mjs';

const time = value => Date.parse(value);
const feedRequest = (query = '', method = 'GET') => new Request('https://aura.example' + upcomingFeedPath + query, { method });
const get = (events, id) => events.find(event => event.id === id);

test('the public feed uses stable terms and adds future dates as the window rolls', async () => {
  const initial = time('2026-12-14T12:00:00Z');
  const later = time('2026-12-15T12:00:00Z');
  const initialList = upcomingPickEvents(initial);
  const laterList = upcomingPickEvents(later);
  const prior = get(initialList, 'panc-daily-2026-12-16');
  const fresh = get(laterList, prior.id);
  assert.equal(await upcomingTermsSha256(prior), await upcomingTermsSha256(fresh));
  assert.ok(get(initialList, 'weather-us-ak-2026-12-14'));
  assert.ok(!get(laterList, 'weather-us-ak-2026-12-14'));
  assert.ok(get(laterList, 'weather-us-ak-2026-12-15'));
  assert.ok(get(laterList, 'space-kp-2026-12-15'));
  assert.ok(get(laterList, 'bls-cpi-2027-01-13'));
  assert.ok(get(laterList, 'usgs-weekly-2026-12-21'));
  assert.ok(!findUpcomingEvent('panc-daily-2026-12-14'));
  assert.ok(!findUpcomingEvent('panc-daily-9999-12-31'));
  assert.ok(!findUpcomingEvent('usgs-weekly-2026-12-23'));
  assert.ok(!findUpcomingEvent('bls-cpi-2027-02-01'));

  const response = await serveUpcomingFeed(feedRequest(), later);
  assert.equal(response.status, 200);
  const summary = await response.json();
  assert.equal(summary.format, 'foundra-aura/upcoming-feed/v1');
  assert.deepEqual(summary.events.map(entry => entry.terms.id), laterList.map(event => event.id));
  const row = summary.events.find(entry => entry.terms.id === fresh.id);
  assert.equal(row.termsSha256, await upcomingTermsSha256(fresh));
  assert.equal(row.status, 'open');
  assert.ok(summary.events.findIndex(entry => entry.status === 'closed') >
    summary.events.findLastIndex(entry => entry.status === 'open'));
  assert.equal((await serveUpcomingFeed(feedRequest('?id=arbitrary'), later)).status, 400);
  assert.equal((await serveUpcomingFeed(feedRequest('', 'POST'), later)).status, 405);
});

test('the collector only adds due generated events and uses the same locked terms', async () => {
  for (const id of ['panc-daily-2026-12-18', 'weather-us-ca-2026-12-24',
    'space-kp-2026-12-20', 'usgs-weekly-2026-12-21', 'bls-cpi-2027-01-13',
    'epl-2026-12-12-sunderland-afc-nottingham-forest-fc']) {
    const event = findUpcomingEvent(id);
    assert.ok(event);
    const start = time(event.resolvesAfter);
    const end = time(event.captureThrough);
    assert.ok(!get(collectableUpcomingEvents(start - 1), id));
    assert.ok(!get(collectableUpcomingEvents(end + 1), id));
    assert.equal(await upcomingTermsSha256(get(collectableUpcomingEvents(end), id)), await upcomingTermsSha256(event));
  }
});

test('the Sports feed rolls forward without changing the terms for an earlier fixture', async () => {
  const now = time('2026-12-11T12:00:00Z');
  const response = await serveUpcomingFeed(feedRequest(), now);
  const feed = await response.json();
  const sports = feed.events.filter(entry => entry.terms.category === 'Sports');
  assert.equal(sports.filter(entry => entry.status === 'open' && entry.terms.id.startsWith('epl-')).length, 19);
  for (const [prefix, count] of [['laliga-', 20], ['serie-a-', 20], ['bundesliga-', 18]]) {
    assert.equal(sports.filter(entry => entry.status === 'open' && entry.terms.id.startsWith(prefix)).length, count);
  }
  const id = 'epl-2026-12-12-sunderland-afc-nottingham-forest-fc';
  const earliest = sports.find(entry => entry.terms.id === id);
  assert.equal(earliest.status, 'open');
  assert.equal(earliest.terms.closesAt, '2026-12-12T00:00:00Z');
  assert.ok(!get(upcomingPickEvents(time('2027-02-01T12:00:00Z')), id));
  assert.equal(await upcomingTermsSha256(findUpcomingEvent(id)), earliest.termsSha256);
  const closed = await serveUpcomingFeed(feedRequest(), time(earliest.terms.closesAt));
  assert.equal((await closed.json()).events.find(entry => entry.terms.id === id).status, 'closed');
});

test('the Sports feed exposes the next three pinned races and waits to collect until after race day', async () => {
  const now = time('2026-12-11T12:00:00Z');
  const response = await serveUpcomingFeed(feedRequest(), now);
  const races = (await response.json()).events.filter(entry => entry.terms.id.startsWith('f1-'));
  assert.deepEqual(races.map(({ terms }) => terms.id), ['f1-bahrain-2027-03-14', 'f1-saudi-arabia-2027-03-21', 'f1-australia-2027-04-04']);
  assert.ok(races.every(entry => entry.status === 'open' && entry.terms.ruleData.sourceLicense === 'CC-BY-4.0'));
  const event = findUpcomingEvent(races[0].terms.id);
  const start = time(event.resolvesAfter);
  assert.ok(!get(collectableUpcomingEvents(start - 1), event.id));
  assert.ok(get(collectableUpcomingEvents(start), event.id));
  assert.ok(!get(collectableUpcomingEvents(time(event.captureThrough) + 1), event.id));
});

test('selected NFL, NBA, NHL and MMA fixtures use one reproducible schedule pin and withhold early results', async () => {
  const now = time('2026-12-11T14:00:00Z');
  const response = await serveUpcomingFeed(feedRequest(), now);
  const rows = (await response.json()).events.filter(row =>
    row.status === 'open' && row.terms.ruleData.sourceAttribution === 'English Wikipedia contributors');
  const bySport = Object.groupBy(rows, ({ terms }) => findUpcomingEvent(terms.id).leagueKey);
  assert.deepEqual(Object.fromEntries(Object.entries(bySport).map(([sport, events]) => [sport, events.length])),
    { nba: 3, mma: 4, nfl: 5, nhl: 3 });
  for (const { terms, termsSha256, evidencePath } of rows) {
    const event = findUpcomingEvent(terms.id);
    assert.equal(await upcomingTermsSha256(event), termsSha256);
    assert.equal(terms.ruleData.sourceLicense, 'CC BY-SA 4.0');
    assert.match(terms.ruleData.scheduleSnapshotUrl, /^https:\/\/en\.wikipedia\.org\/w\/rest\.php\/v1\/revision\/\d+$/u);
    assert.match(terms.ruleData.scheduleSnapshotSha256, /^[a-f0-9]{64}$/u);
    const start = time(event.resolvesAfter);
    assert.ok(!get(collectableUpcomingEvents(start - 1), event.id));
    assert.ok(get(collectableUpcomingEvents(start), event.id));
    const pending = await serveUpcomingEvidence(new Request('https://aura.example' + evidencePath), {
      now: start - 1, requestArchive: () => assert.fail('Early requests may not fetch an archive.'),
    });
    assert.equal(pending.status, 404);
    assert.deepEqual(await pending.json(), { status: 'pending' });
  }
});

test('a past rolling ID retains an archive URL after it leaves the visible feed', async () => {
  const now = time('2027-02-01T13:00:00Z');
  const id = 'panc-daily-2026-12-18';
  assert.ok(!get(upcomingPickEvents(now), id));
  const event = findUpcomingEvent(id);
  const station = event.ruleData.stationUrl;
  const timestamp = '2026-12-18T20:53:00+00:00';
  const capture = new TextEncoder().encode(JSON.stringify({
    type: 'FeatureCollection', features: [{ type: 'Feature', id: `${station}/observations/${timestamp}`,
      properties: { station, timestamp, rawMessage: 'PANC 182053Z RMK AO2 T10501069' } }],
  }));
  const record = await createUpcomingEvidence(event, capture, '2026-12-18T21:15:00.000Z');
  const response = await serveUpcomingEvidence(new Request(`https://aura.example${upcomingEvidencePath}?id=${id}`), {
    now,
    requestArchive: async url => {
      assert.match(url, /\/aura-event-evidence\/evidence\/panc-daily-2026-12-18\.json$/);
      return Response.json(record);
    },
  });
  assert.equal(response.status, 200);
  assert.deepEqual(await response.json(), record);
});
