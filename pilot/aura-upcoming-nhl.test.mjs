import assert from 'node:assert/strict';
import test from 'node:test';
import { nhlEvents, replayNhlGame } from './aura-upcoming-nhl.mjs';

const [carolina, newJersey, florida] = nhlEvents;
const fixture = carolina.ruleData.fixture;
const example = ({ score = '2–3', date = 'December 13', away = 'Boston',
  home = '[[2026–27 Carolina Hurricanes season|Carolina]]', method = 'OT',
  record = '17–13–2', points = '36', url = fixture.gamecenterUrl } = {}) =>
  `| 32 || ${date} || ${away} || ${score} || ${home} || ${method} || Example || 18,000 || ${record} || ${points} || <ref>{{cite web |title=Game log |url=${url} |website=NHL.com}}</ref>`;

const response = (source, changes = {}) => new TextEncoder().encode(JSON.stringify({
  id: carolina.ruleData.wikipediaPageId,
  title: carolina.ruleData.wikipediaTitle,
  latest: { id: carolina.ruleData.scheduleRevisionId + 1, timestamp: '2026-12-14T06:00:00Z' },
  content_model: 'wikitext',
  license: { url: 'https://creativecommons.org/licenses/by-sa/4.0/deed.en' },
  source,
  ...changes,
}));

test('three distinct NHL fixture IDs bind licensed immutable announcement revisions', () => {
  assert.deepEqual(nhlEvents.map(event => event.ruleData.fixture.gameId), ['2026020527', '2026020567', '2026020568']);
  assert.equal(carolina.closesAt, '2026-12-13T05:00:00Z');
  assert.equal(newJersey.ruleData.minRevisionAt, '2026-12-19T17:00:00Z');
  assert.equal(florida.captureThrough, '2026-12-27T05:00:00Z');
  for (const event of nhlEvents) {
    assert.equal(event.ruleData.sourceLicense, 'CC BY-SA 4.0');
    assert.equal(event.leagueKey, 'nhl');
    assert.match(event.ruleData.scheduleSnapshotUrl, /\/revision\/\d+$/u);
    assert.match(event.ruleData.scheduleSnapshotSha256, /^[a-f0-9]{64}$/u);
  }
});

test('exact dated Boston–Florida historical game row replays full-time 3–7', () => {
  const past = {
    ...fixture,
    localDateLabel: 'December 8',
    home: 'Florida Panthers',
    homeLabel: 'Florida',
    gamecenterUrl: 'https://www.nhl.com/gamecenter/bos-vs-fla/2026/12/08/2026020488',
  };
  const history = '| 29 || December 8 || Boston || 3–7 || [[2026–27 Florida Panthers season|Florida]] ||  || Swayman || 19,118 || 17–11–1 || 35 || <ref>{{cite web |title=Boston Bruins - Florida Panthers - Dec 8, 2026 |url=https://www.nhl.com/gamecenter/bos-vs-fla/2026/12/08/2026020488 |website=NHL.com |access-date=December 8, 2026 |date=December 8, 2026}}</ref>';
  assert.deepEqual(replayNhlGame(history, past), { verdict: 'yes', displayValue: 'Boston 3–7 Florida (final)' });
});

test('home wins and losses use complete results, while unfinished or changed games stay pending', () => {
  assert.deepEqual(carolina.replay(response(example())), { verdict: 'yes', displayValue: 'Boston 2–3 Carolina (final OT)' });
  assert.deepEqual(carolina.replay(response(example({ score: '4–3', method: 'SO' }))), {
    verdict: 'no', displayValue: 'Boston 4–3 Carolina (final SO)',
  });
  for (const row of [
    example({ score: '–' }),
    example({ score: '3–3' }),
    example({ method: 'LIVE' }),
    example({ date: 'December 14' }),
    example({ url: fixture.gamecenterUrl.replace('2026020527', '2026020528') }),
    example({ home: 'New Jersey' }),
    example({ record: '0–0–0', points: '' }),
    example({ record: '17–13–2', points: '35' }),
    '<!--\n' + example() + '\n-->',
  ]) assert.equal(carolina.replay(response(row)), null);
});

test('duplicates, an unlicensed page, or a pregame revision cannot settle', () => {
  assert.throws(() => carolina.replay(response([example(), example()].join('\n'))), /conflicting/);
  assert.throws(() => carolina.replay(response(example(), { license: { url: 'https://example.com' } })), /licensed page/);
  assert.equal(carolina.replay(response(example(), {
    latest: { id: carolina.ruleData.scheduleRevisionId + 1, timestamp: '2026-12-13T17:59:00Z' },
  })), null);
});
