import assert from 'node:assert/strict';
import { test } from 'node:test';
import { formulaOneEvents } from './aura-f1db-events.mjs';
import { collectableUpcomingEvents, findUpcomingEvent, upcomingEvents, upcomingPickEvents } from './aura-upcoming-events.mjs';
import { upcomingTerms } from './aura-upcoming-evidence.mjs';
import { serveUpcomingFeed, upcomingFeedPath } from './aura-upcoming-evidence-route.mjs';
import { openFootballEvents } from './aura-upcoming-sports.mjs';

const day = 86_400_000;

function fixtureWindow(event, lookaheadDays) {
  const close = Date.parse(event.closesAt);
  return { id: event.id, event, close, firstListed: close - lookaheadDays * day, lastListed: close + 14 * day,
    firstCapture: Date.parse(event.resolvesAfter), lastCapture: Date.parse(event.captureThrough) };
}

const fixtures = [
  ...openFootballEvents.map(event => fixtureWindow(event, 14)),
  ...formulaOneEvents.map(event => fixtureWindow(event, 120)),
];
const fixtureIds = new Set(fixtures.map(({ id }) => id));

function around(instants) {
  return new Set(instants.flatMap(time => [time - 1, time, time + 1]));
}

function fixtureRows(events, now) {
  const ids = events.map(event => event.id);
  assert.equal(new Set(ids).size, ids.length, `Duplicate ID at ${new Date(now).toISOString()}`);
  return events.filter(event => fixtureIds.has(event.id));
}

test('each scheduled sport enters and leaves the public board at its locked window boundaries', () => {
  const times = around(fixtures.flatMap(fixture => [fixture.firstListed, fixture.close, fixture.lastListed]));
  for (const now of times) {
    const expected = fixtures.filter(fixture => fixture.firstListed <= now && now <= fixture.lastListed);
    const actual = fixtureRows(upcomingPickEvents(now), now);
    const stamp = new Date(now).toISOString();
    assert.deepEqual(new Set(actual.map(event => event.id)), new Set(expected.map(fixture => fixture.id)), stamp);
    const open = expected.filter(fixture => now < fixture.close).map(fixture => fixture.close).sort((a, b) => a - b);
    const closed = expected.filter(fixture => now >= fixture.close).map(fixture => fixture.close).sort((a, b) => b - a);
    assert.deepEqual(actual.map(event => Date.parse(event.closesAt)), [...open, ...closed], stamp);
  }
});

test('the feed marks football and Formula 1 picks closed at the exact cutoff', async () => {
  const request = new Request('https://aura.example' + upcomingFeedPath);
  for (const event of [openFootballEvents[0], formulaOneEvents[0]]) {
    const close = Date.parse(event.closesAt);
    for (const now of around([close])) {
      const response = await serveUpcomingFeed(request, now);
      assert.equal(response.status, 200);
      const { events } = await response.json();
      const row = events.find(entry => entry.terms.id === event.id);
      assert.equal(row?.status, now < close ? 'open' : 'closed', event.id);
      assert.deepEqual(row.terms, upcomingTerms(event));
    }
  }
});

test('the scheduled sports collector includes exactly the fixtures inside their locked capture windows', () => {
  const times = around(fixtures.flatMap(fixture => [fixture.firstCapture, fixture.lastCapture]));
  for (const now of times) {
    const expected = fixtures.filter(fixture => fixture.firstCapture <= now && now <= fixture.lastCapture);
    const actual = fixtureRows(collectableUpcomingEvents(now), now);
    assert.deepEqual(new Set(actual.map(event => event.id)), new Set(expected.map(fixture => fixture.id)),
      new Date(now).toISOString());
  }
});

test('every scheduled ID is unique and still resolves to its locked terms after leaving the board', () => {
  const ids = [...fixtures, ...upcomingEvents].map(event => event.id);
  assert.equal(new Set(ids).size, ids.length);
  const afterSeason = Math.max(...fixtures.map(fixture => fixture.lastListed)) + 1;
  assert.deepEqual(fixtureRows(upcomingPickEvents(afterSeason), afterSeason), []);
  for (const { id, event } of fixtures) {
    const archived = findUpcomingEvent(id);
    assert.ok(archived, id);
    assert.deepEqual(upcomingTerms(archived), upcomingTerms(event), id);
  }
});
