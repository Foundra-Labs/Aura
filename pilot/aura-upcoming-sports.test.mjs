import assert from 'node:assert/strict';
import { test } from 'node:test';
import { createUpcomingEvidence, replayUpcomingEvidence, upcomingTermsSha256 } from './aura-upcoming-evidence.mjs';
import { openFootballEvents, sportsEvent } from './aura-upcoming-sports.mjs';

const { ruleData, replay } = sportsEvent;
const fixture = {
  round: ruleData.stage, date: ruleData.date, time: ruleData.localKickoff,
  team1: ruleData.home, team2: ruleData.away,
};
const encode = value => new TextEncoder().encode(JSON.stringify(value));
const archive = (...matches) => encode({ name: ruleData.league, matches });

test('commits to one declared community archive, official schedule and bounded result window', () => {
  assert.equal(ruleData.officialFixtureId, '129070');
  assert.equal(ruleData.officialScheduleUrl, 'https://www.premierleague.com/en/match/129070');
  assert.equal(ruleData.sourceLicense, 'CC0-1.0');
  assert.equal(new URL(sportsEvent.sourceUrl).host, 'raw.githubusercontent.com');
  const close = Date.parse(sportsEvent.closesAt);
  const start = Date.parse(sportsEvent.resolvesAfter);
  const end = Date.parse(sportsEvent.captureThrough);
  assert.ok(close < start && end - start === 7 * 86400000);
});

test('evaluates the provider full-time score, including a draw', () => {
  const cases = [
    [[3, 1], 'yes', 'Liverpool 3–1 Leeds United (full time)'],
    [[0, 2], 'no', 'Liverpool 0–2 Leeds United (full time)'],
    [[2, 2], 'no', 'Liverpool 2–2 Leeds United (full time)'],
  ];
  for (const [ft, verdict, displayValue] of cases) {
    assert.deepEqual(replay(archive({ ...fixture, score: { ht: [0, 1], ft } })), { verdict, displayValue });
  }
});

test('ignores mismatched fixtures and unreported, incomplete, postponed or shifted results', () => {
  const noFinals = [
    fixture, { ...fixture, score: { ht: [1, 0] } }, { ...fixture, score: { ft: null } },
    { ...fixture, score: { ft: [1, 0] }, status: 'postponed' },
    { ...fixture, score: { ft: [1, 0] }, status: 'inProgress' },
    { ...fixture, score: { ft: [1, 0] }, date: '2026-12-13' },
    { ...fixture, score: { ft: [1, 0] }, time: '17:30' },
    { ...fixture, score: { ft: [1, 0] }, round: 'Matchday 16' },
    { ...fixture, score: { ft: [1, 0] }, team1: fixture.team2, team2: fixture.team1 },
  ];
  assert.equal(replay(archive()), null);
  for (const row of noFinals) assert.equal(replay(archive(row)), null);
  assert.equal(replay(archive({ ...fixture, liveScore: [1, 0], result: 'home' })), null);
});

test('rejects ambiguous fixtures, malformed scores, wrong leagues, and unsafe input', () => {
  assert.throws(() => replay(archive(fixture, { ...fixture, score: { ft: [1, 0] } })), /conflicting copies/);
  for (const ft of [[1], [1, 0, 0], ['1', 0], [-1, 0], [1.5, 0], [Number.MAX_SAFE_INTEGER + 1, 0]]) {
    assert.throws(() => replay(archive({ ...fixture, score: { ft } })), /integer scores/);
  }
  assert.throws(() => replay(encode({ name: 'Other league', matches: [fixture] })), /committed league/);
  assert.throws(() => replay(archive({ ...fixture, score: [1, 0] })), /score is malformed/);
  assert.throws(() => replay(archive(null)), /fixture schema/);
  assert.throws(() => replay(new Uint8Array([0xff])), /UTF-8|valid for encoding/i);
  assert.throws(() => replay(new Uint8Array(ruleData.maxArchiveBytes + 1)), /256 KiB/);
});

const arsenalMatch = openFootballEvents.find(event => event.id === 'epl-2026-12-19-arsenal-fc-manchester-united-fc');
const arsenalFixture = { round: 'Matchday 16', date: '2026-12-19', team1: 'Arsenal FC', team2: 'Manchester United FC' };

test('pins unique dated season events while preserving the existing Liverpool terms', async () => {
  const premierLeague = openFootballEvents.filter(event => event.leagueKey === 'epl');
  assert.equal(premierLeague.length, 239);
  assert.equal(new Set(openFootballEvents.map(event => event.id)).size, 907);
  assert.ok(openFootballEvents.every(event => event.category === 'Sports' && event.id.length <= 128 &&
    new Date(event.ruleData.date).toISOString().slice(0, 10) === event.ruleData.date));
  assert.equal(premierLeague.filter(event => event.ruleData.date === '2026-12-12').length, 9);
  assert.equal(premierLeague.filter(event => event.ruleData.date === '2026-12-19').length, 10);
  assert.equal(arsenalMatch.closesAt, '2026-12-19T00:00:00Z');
  assert.equal(arsenalMatch.resolvesAfter, '2026-12-20T00:00:00Z');
  assert.equal(arsenalMatch.captureThrough, '2026-12-27T00:00:00Z');
  assert.equal(arsenalMatch.ruleData.localKickoff, undefined);
  assert.equal(arsenalMatch.ruleData.sourceLicense, 'CC0-1.0');
  assert.match(arsenalMatch.ruleData.scheduleSnapshotUrl, /\/e6744429ee395bc86f247348c6184bb08d4eb361\//);
  assert.equal(arsenalMatch.ruleData.scheduleSnapshotSha256, 'bb91f0ab3e8359df163bb9ec98549bfed85e200dd4c32f3bd606b5890d932dd2');
  assert.equal(arsenalMatch.sourceUrl, sportsEvent.sourceUrl);
  assert.equal(premierLeague.at(-1).closesAt, '2027-05-29T22:30:00Z');
  assert.equal(await upcomingTermsSha256(sportsEvent), 'c2ddb1def9fa5efd8bbb1ad1f3ab8cac6b413c53c93f29e3a63aea34387784da');
});

test('each continental league locks its own date, result feed, score and evidence window', () => {
  for (const [key, length, file, zone] of [
    ['laliga', 230, 'es.1.json', 'Europe/Madrid'],
    ['serie-a', 240, 'it.1.json', 'Europe/Rome'],
    ['bundesliga', 198, 'de.1.json', 'Europe/Berlin'],
  ]) {
    const events = openFootballEvents.filter(event => event.leagueKey === key);
    assert.equal(events.length, length);
    const [event] = events;
    const rule = event.ruleData;
    assert.ok(event.sourceUrl.endsWith('/' + file));
    assert.ok(rule.scheduleSnapshotUrl.endsWith('/' + file));
    assert.equal(rule.timezone, zone);
    assert.equal(Date.parse(`${rule.date}T00:00:00Z`) - Date.parse(event.closesAt), 150 * 60_000);
    const match = { date: rule.date, round: rule.stage, team1: rule.home, team2: rule.away, score: { ft: [2, 0] } };
    const encodeFor = (name, row) => new TextEncoder().encode(JSON.stringify({ name, matches: [row] }));
    assert.equal(event.replay(encodeFor(rule.league, match)).verdict, 'yes');
    assert.equal(event.replay(encodeFor(rule.league, { ...match, date: '2027-07-01' })), null);
    assert.throws(() => event.replay(encodeFor('Other league', match)), /committed league/);
  }
});

test('a dated rule accepts only the exact fixture full-time result and preserves draws as No', () => {
  assert.deepEqual(arsenalMatch.replay(archive({ ...arsenalFixture, time: '20:30', score: { ft: [3, 1] } })),
    { verdict: 'yes', displayValue: 'Arsenal 3–1 Manchester United (full time)' });
  assert.equal(arsenalMatch.replay(archive({ ...arsenalFixture, score: { ft: [2, 2] } })).verdict, 'no');
  assert.equal(arsenalMatch.replay(archive({ ...arsenalFixture, status: 'final', score: { ft: [0, 1] } })).verdict, 'no');
  for (const row of [arsenalFixture, { ...arsenalFixture, score: { ht: [3, 1] } },
    { ...arsenalFixture, date: '2026-12-20', score: { ft: [3, 1] } },
    { ...arsenalFixture, round: 'Matchday 17', score: { ft: [3, 1] } },
    { ...arsenalFixture, team1: 'Manchester United FC', team2: 'Arsenal FC', score: { ft: [3, 1] } },
    { ...arsenalFixture, status: 'postponed', score: { ft: [3, 1] } },
    { ...arsenalFixture, status: 'inProgress', score: { ft: [3, 1] } }]) {
    assert.equal(arsenalMatch.replay(archive(row)), null);
  }
  assert.throws(() => arsenalMatch.replay(archive(arsenalFixture,
    { ...arsenalFixture, date: '2026-12-20', score: { ft: [3, 1] } })), /conflicting copies/);
  assert.throws(() => arsenalMatch.replay(archive({ ...arsenalFixture, score: { ft: [3, -1] } })), /integer scores/);
});

test('only a bounded, rule-matching final can produce a dated archive', async () => {
  const finalBytes = archive({ ...arsenalFixture, score: { ft: [1, 2] } });
  const capturedAt = '2026-12-20T00:00:00.000Z';
  await assert.rejects(createUpcomingEvidence(arsenalMatch, finalBytes, '2026-12-19T23:59:59.999Z'), /collection window/);
  await assert.rejects(createUpcomingEvidence(arsenalMatch, finalBytes, '2026-12-27T00:00:00.001Z'), /collection window/);
  assert.equal(await createUpcomingEvidence(arsenalMatch, archive(arsenalFixture), capturedAt), null);
  const receipt = await createUpcomingEvidence(arsenalMatch, finalBytes, capturedAt);
  const result = await replayUpcomingEvidence(arsenalMatch, receipt);
  assert.equal(result.verdict, 'no');
  assert.equal(result.displayValue, 'Arsenal 1–2 Manchester United (full time)');
  assert.equal(result.evidenceSha256, receipt.evidenceSha256);
  await assert.rejects(replayUpcomingEvidence(arsenalMatch, { ...receipt, verdict: 'yes' }), /independent replay/);
});
