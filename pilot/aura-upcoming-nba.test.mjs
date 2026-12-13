import assert from 'node:assert/strict';
import { test } from 'node:test';
import { nbaEvents, replayNbaGame } from './aura-upcoming-nba.mjs';
import { createUpcomingEvidence, replayUpcomingEvidence } from './aura-upcoming-evidence.mjs';

const [knicks, celtics, lakers] = nbaEvents;
const encode = value => new TextEncoder().encode(JSON.stringify(value));
const section = rows => `== Game log ==\n=== Preseason ===\n=== Regular season ===\n${rows}\n=== Playoffs ===\n`;
const license = { url: 'https://creativecommons.org/licenses/by-sa/4.0/deed.en' };
const stamp = time => new Date(time).toISOString();

function scoreRow(fixture, { winner = 'won', pointsFor = 111, pointsAgainst = 104, scheduled = false } = {}) {
  const { gameNumber, dateLabel, watchedIsHome, opponentArticle, opponentLabel, nbaGameId } = fixture;
  const marker = scheduled ? '<!-- {{Game-won}}, {{Game-lost}} -->' : `{{Game-${winner}}}`;
  const score = scheduled ? `<!--{{NBA game|id=${nbaGameId}|pf=|pa=}}-->` :
    `{{NBA game|id=${nbaGameId}|pf=${pointsFor}|pa=${pointsAgainst}}}`;
  return `|- ${marker}\n| ${gameNumber}\n| ${dateLabel}\n| ${watchedIsHome ? '' : '@ '}[[${opponentArticle}|${opponentLabel}]]\n| ${score}`;
}

function revision(event, source, overrides = {}) {
  const terms = event.ruleData;
  return {
    id: terms.scheduleRevisionId + 1,
    page: { id: terms.wikipediaPageId, title: terms.wikipediaTitle },
    timestamp: event.resolvesAfter,
    license,
    content_model: 'wikitext',
    source,
    ...overrides,
  };
}

function expectReplay(event, fixtureSource, verdict, displayValue) {
  assert.deepEqual(event.replay(encode(revision(event, fixtureSource))), { verdict, displayValue });
}

test('NBA fixture pins use verified dated regular-season snapshots and close before venue-local midnight', () => {
  assert.deepEqual(nbaEvents.map(event => [event.id, event.ruleData.fixture.date, event.ruleData.scheduleRevisionId]), [
    ['nba-0022600345', '2026-12-12', 1390866945], ['nba-0022600349', '2026-12-13', 1390884832],
    ['nba-0022600365', '2026-12-14', 1390872517],
  ]);
  for (const event of nbaEvents) {
    const data = event.ruleData;
    assert.equal(event.leagueKey, 'nba');
    assert.equal(event.leagueLabel, 'NBA');
    assert.equal(event.closesAt, `${data.fixture.date}T04:30:00Z`);
    assert.ok(event.closesAt < data.minRevisionAt);
    assert.ok(data.minRevisionAt < event.resolvesAfter && event.resolvesAfter < event.captureThrough);
    assert.match(data.scheduleSnapshotUrl, /\/revision\/\d+$/u);
    assert.match(data.scheduleSnapshotSha256, /^[a-f0-9]{64}$/u);
    assert.equal(data.sourceAttribution, 'English Wikipedia contributors');
    assert.equal(data.sourceLicense, 'CC BY-SA 4.0');
  }
});

test('replays completed regular-season historical rows and interprets points from the watched team perspective', () => {
  // Score-row excerpt from English Wikipedia contributors, CC BY-SA 4.0.
  // https://en.wikipedia.org/w/rest.php/v1/revision/1383158390
  const historical = `|-{{Game-lost}}
| 1
| October 22
| [[2025–26 Philadelphia 76ers season|Philadelphia]]
| {{NBA game|id=0022500083|pf=116|pa=117}}`;
  assert.deepEqual(replayNbaGame(section(historical), { gameNumber: 1, dateLabel: 'October 22', nbaGameId: '0022500083',
    homeTeam: 'Boston Celtics', awayTeam: 'Philadelphia 76ers', watchedIsHome: true,
    opponentLabel: 'Philadelphia', opponentArticle: '2025–26 Philadelphia 76ers season' }),
  { verdict: 'no', displayValue: 'Boston Celtics 116–117 Philadelphia 76ers (final)' });
  const watchedAway = knicks.ruleData.fixture;
  expectReplay(knicks, section(scoreRow(watchedAway)), 'no', 'Miami Heat 104–111 New York Knicks (final)');
  expectReplay(knicks, section(scoreRow(watchedAway, { winner: 'lost', pointsFor: 103 })), 'yes',
    'Miami Heat 104–103 New York Knicks (final)');
  expectReplay(lakers, section(scoreRow(lakers.ruleData.fixture).replace('[[2026–27 New Orleans Pelicans season|New Orleans]]',
    'New Orleans')), 'yes', 'Los Angeles Lakers 111–104 New Orleans Pelicans (final)');
});

test('leaves scheduled, postponed, shifted, ambiguous, and invalid final scores unresolved', () => {
  const fixture = celtics.ruleData.fixture;
  const finished = scoreRow(fixture);
  // The postponed marker mirrors the 2024–25 Lakers season, CC BY-SA 4.0, revision 1381255597.
  const postponed = '|- style="background:#ccc;"\n| —\n| December 13\n| @ [[2026–27 Brooklyn Nets season|Brooklyn]]\n' +
    '| colspan="6" | Postponed. Makeup date January 12.';
  const negatives = [scoreRow(fixture, { scheduled: true }), postponed, '', finished + '\n' + finished,
    finished.replace('December 13', 'December 14'), finished.replace('| 25\n', '| 26\n'),
    finished.replace('| @ ', '| '), finished.replace('Brooklyn Nets season|Brooklyn', 'Boston Celtics season|Brooklyn'),
    finished.replace(fixture.nbaGameId, '0022600000'), finished.replace('pf=111|pa=104', 'pf=104|pa=104'),
    finished.replace('pf=111|pa=104', 'pf=-1|pa=104'), finished.replace('pf=111|pa=104', 'pf=9007199254740992|pa=104'),
    finished.replace('{{Game-won}}', '{{Game-lost}}'), finished.replace('{{Game-won}}', '<!--{{Game-won}}-->'),
    finished.replace('| {{NBA game', '| <!--{{NBA game').replace('|pa=104}}', '|pa=104}}-->')];
  for (const source of negatives) assert.equal(celtics.replay(encode(revision(celtics, section(source)))), null);
  assert.equal(replayNbaGame(`== Game log ==\n=== Preseason ===\n${finished}\n=== Regular season ===\n\n`, fixture), null);
  assert.equal(replayNbaGame(`== Game log ==\n=== Regular season ===\n${finished}\n=== Regular season ===\n${finished}`, fixture), null);
});

test('archives licensed original revision bytes and rejects mismatched or early records', async () => {
  const source = section(scoreRow(lakers.ruleData.fixture));
  const archiveBytes = encode(revision(lakers, source));
  const capture = await createUpcomingEvidence(lakers, archiveBytes, stamp(lakers.resolvesAfter));
  assert.equal(capture.verdict, 'yes');
  assert.equal(capture.terms.ruleData.sourceLicenseUrl, 'https://creativecommons.org/licenses/by-sa/4.0/');
  assert.equal((await replayUpcomingEvidence(lakers, capture)).verdict, 'yes');
  assert.deepEqual(Array.from(archiveBytes), Array.from(atob(capture.captureBase64), c => c.charCodeAt(0)));
  const record = revision(lakers, source);
  const current = { ...record.page, latest: { id: record.id, timestamp: record.timestamp }, license, source, content_model: 'wikitext' };
  assert.deepEqual(lakers.replay(encode(current)), lakers.replay(archiveBytes));
  assert.equal(lakers.replay(encode({ ...record, id: lakers.ruleData.scheduleRevisionId - 1 })), null);
  assert.equal(lakers.replay(encode({ ...record, timestamp: lakers.closesAt })), null);
  assert.throws(() => lakers.replay(encode({ ...record, license: { url: 'https://example.org/' } })), /licensed page/);
  assert.throws(() => lakers.replay(encode({ ...record, page: { ...record.page, id: 123 } })), /licensed page/);
});
