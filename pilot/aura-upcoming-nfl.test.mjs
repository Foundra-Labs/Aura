import assert from 'node:assert/strict';
import { test } from 'node:test';
import { createUpcomingEvidence, replayUpcomingEvidence } from './aura-upcoming-evidence.mjs';
import { nflEvents, readNflScheduleRow, replayNflSchedule } from './aura-upcoming-nfl.mjs';

const first = nflEvents[0];
const fixture = first.ruleData.fixture;
const encode = value => new TextEncoder().encode(JSON.stringify(value));

function row({ marker = '{{Game-won}}', week = '[[#Week 14: vs. Tennessee Titans|14]]', date = 'December 13',
  opponent = '[[2026 Tennessee Titans season|Tennessee Titans]]', result = "'''W''' 31–30 {{small|(OT)}}",
  recap = `[${fixture.recapUrl} Recap]` } = {}) {
  return `|- ${marker}
! ${week}
| ${date}
| 1:00{{nbsp}}p.m.
| ${opponent}
| ${result}
| 10–3
| Ford Field
| Fox
| ${recap}`;
}

function sourceText(...rows) {
  return `==Regular season==
===Schedule===
{| class="wikitable"
! Week
! Date
! Time ([[Eastern Time Zone|ET]])
! Opponent
! Result
! Record
! Venue
! TV
! Recap
${rows.join('\n')}
|}
===Game summaries===
See individual matches.`;
}

function revision(source, { pageId = first.ruleData.wikipediaPageId, title = first.ruleData.wikipediaTitle,
  id = first.ruleData.scheduleRevisionId + 1, timestamp = '2026-12-13T22:30:00Z',
  license = 'https://creativecommons.org/licenses/by-sa/4.0/deed.en' } = {}) {
  return encode({ id: pageId, title, latest: { id, timestamp }, content_model: 'wikitext',
    license: { url: license }, source });
}

test('lists pinned, distinct Wikipedia NFL fixtures for Detroit and Seattle', () => {
  assert.equal(nflEvents.length, 8);
  assert.equal(new Set(nflEvents.map(event => event.id)).size, 8);
  assert.ok(nflEvents.every(event => event.leagueKey === 'nfl' && event.category === 'Sports' &&
    event.ruleData.sourceLicense === 'CC BY-SA 4.0' &&
    event.ruleData.fixture.recapUrl.startsWith('https://www.nfl.com/games/') &&
    event.sourceUrl.startsWith('https://en.wikipedia.org/w/rest.php/v1/page/')));
  assert.equal(first.ruleData.scheduleRevisionId, 1390835368);
  assert.equal(first.closesAt, '2026-12-13T00:00:00.000Z');
  assert.equal(first.resolvesAfter, '2026-12-14T09:00:00.000Z');
  assert.equal(first.captureThrough, '2026-12-21T09:00:00.000Z');
  assert.equal(nflEvents.find(event => event.id === 'nfl-lions-at-vikings-2026-reg-15').ruleData.fixture.site, 'away');
});

test('replays exactly the selected regular-season date, opponent, marker and final score', () => {
  assert.deepEqual(replayNflSchedule(sourceText(row()), fixture), {
    verdict: 'yes', displayValue: 'Detroit Lions 31–30 Tennessee Titans (final)',
  });
  assert.equal(replayNflSchedule(sourceText(row({ date: '{{dow tooltip|December 13, 2026}}', marker: '{{Game-lost}}',
    result: "'''L''' 27–34" })), fixture).verdict, 'no');
  assert.equal(replayNflSchedule(sourceText(row({ date: '[[NFL regular season|December 13]]', marker: '{{Game-tied}}',
    result: "'''T''' 27–27" })), fixture).verdict, 'no');
  assert.ok(readNflScheduleRow(sourceText(row({ week: '14 <!--wait for summary-->' })), fixture));
  assert.throws(() => replayNflSchedule(sourceText(row({ result: "'''L''' 27–34" })), fixture), /disagrees/);
  assert.throws(() => replayNflSchedule(sourceText(row({ result: "'''W''' 27–unknown" })), fixture), /malformed/);
  assert.throws(() => replayNflSchedule(sourceText(row(), row({ week: '14' })), fixture), /conflicting rows/);
});

test('ignores kickoff changes on the same date and keeps moved, cancelled and unverified fixtures unresolved', () => {
  assert.equal(replayNflSchedule(sourceText(row()).replace('1:00{{nbsp}}p.m.', '8:20{{nbsp}}p.m.'), fixture).verdict, 'yes');
  const unresolved = [
    row({ marker: '<!--{{Game-won}} or {{Game-lost}}-->', result: '<!--RESULT-->' }),
    row({ marker: '{{Game-cancelled}}', result: 'Cancelled' }), row({ marker: '{{Game-postponed}}' }),
    row({ date: 'December 14' }), row({ date: 'December 13/14' }), row({ date: 'December 13, 2027' }),
    row({ week: '15' }), row({ opponent: 'at [[2026 Tennessee Titans season|Tennessee Titans]]' }),
    row({ opponent: '[[2026 Atlanta Falcons season|Atlanta Falcons]]' }),
    row({ recap: `<!--[${fixture.recapUrl} Recap]-->` }),
    row({ recap: '[https://www.nfl.com/games/a-different-fixture Recap]' }),
  ];
  for (const candidate of unresolved) assert.equal(replayNflSchedule(sourceText(candidate), fixture), null);
  assert.equal(replayNflSchedule(sourceText(row()).replace('==Regular season==', '==Preseason=='), fixture), null);
});

test('checks wiki identity and revision bounds before archiving or replaying an NFL result', async () => {
  const source = sourceText(row());
  assert.equal(first.replay(revision(source, { timestamp: '2026-12-12T23:59:59Z' })), null);
  assert.equal(first.replay(revision(source, { timestamp: '2026-12-21T09:00:01Z' })), null);
  assert.equal(first.replay(revision(source, { id: first.ruleData.scheduleRevisionId - 1 })), null);
  assert.throws(() => first.replay(revision(source, { pageId: 123 })), /licensed page/);
  assert.throws(() => first.replay(revision(source, { title: 'Wrong page' })), /licensed page/);
  assert.throws(() => first.replay(revision(source, { license: 'https://example.test/terms' })), /licensed page/);
  const bytes = revision(source);
  await assert.rejects(createUpcomingEvidence(first, bytes, '2026-12-14T08:59:59.999Z'), /collection window/);
  const receipt = await createUpcomingEvidence(first, bytes, first.resolvesAfter);
  assert.equal(receipt.verdict, 'yes');
  assert.equal((await replayUpcomingEvidence(first, receipt)).displayValue, 'Detroit Lions 31–30 Tennessee Titans (final)');
  await assert.rejects(replayUpcomingEvidence(first, { ...receipt, verdict: 'no' }), /independent replay/);
});
