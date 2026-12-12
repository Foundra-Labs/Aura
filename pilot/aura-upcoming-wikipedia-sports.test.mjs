import assert from 'node:assert/strict';
import { test } from 'node:test';
import { createWikipediaSportsEvent, readWikipediaRevision } from './aura-wikipedia-sports.mjs';
import { createUpcomingEvidence, replayUpcomingEvidence } from './aura-upcoming-evidence.mjs';

const source = { title: 'Example team season', pageId: 600, revisionId: 700, snapshotSha256: 'a'.repeat(64) };
const license = { url: 'https://creativecommons.org/licenses/by-sa/4.0/deed.en' };
const encode = value => new TextEncoder().encode(JSON.stringify(value));
const time = '2027-01-02T12:00:00Z';
const page = { id: 600, title: source.title, content_model: 'wikitext', license,
  latest: { id: 702, timestamp: time }, source: 'Completed match, 2–1' };
const event = createWikipediaSportsEvent({ id: 'example-wiki-2027-01-01', leagueKey: 'example', leagueLabel: 'Example',
  question: 'Will the home team win?', closesAt: '2027-01-01T00:00:00Z', resolvesAfter: '2027-01-02T00:00:00Z',
  captureThrough: '2027-01-09T00:00:00Z', source, fixture: { date: '2027-01-01' }, ruleText: 'Use the full-time score.',
  parser: 'example/v1', minRevisionAt: '2027-01-01T18:00:00Z', replay: text => text === page.source
    ? { verdict: 'yes', displayValue: 'Home 2–1 Away' } : null });

test('licensed Wikimedia page and immutable revision responses replay the same score', async () => {
  const snapshot = { id: page.latest.id, timestamp: time, page: { id: page.id, title: page.title },
    content_model: 'wikitext', license, source: page.source };
  assert.deepEqual(readWikipediaRevision(encode(page), source), readWikipediaRevision(encode(snapshot), source));
  const archive = await createUpcomingEvidence(event, encode(page), '2027-01-02T13:00:00.000Z');
  assert.equal((await replayUpcomingEvidence(event, archive)).verdict, 'yes');
  assert.equal(await createUpcomingEvidence(event, encode(page), '2027-01-02T11:59:59.999Z'), null);
  assert.equal(event.ruleData.scheduleSnapshotUrl, 'https://en.wikipedia.org/w/rest.php/v1/revision/700');
  assert.equal(event.ruleData.sourcePageUrl, 'https://en.wikipedia.org/wiki/Example_team_season');
});

test('archive identity, license and revision chronology must match the committed fixture', () => {
  assert.throws(() => event.replay(encode({ ...page, id: 601 })), /licensed page/);
  assert.throws(() => event.replay(encode({ ...page, title: 'Moved article' })), /licensed page/);
  assert.throws(() => event.replay(encode({ ...page, license: { url: 'https://example.com/license' } })), /licensed page/);
  assert.equal(event.replay(encode({ ...page, latest: { id: 699, timestamp: time } })), null);
  assert.equal(event.replay(encode({ ...page, latest: { id: 702, timestamp: '2027-01-01T15:00:00Z' } })), null);
  assert.equal(event.replay(encode({ ...page, latest: { id: 702, timestamp: '2027-01-09T01:00:00Z' } })), null);
});
