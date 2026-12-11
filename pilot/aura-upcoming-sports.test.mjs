import assert from 'node:assert/strict';
import { test } from 'node:test';
import { sportsEvent } from './aura-upcoming-sports.mjs';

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
