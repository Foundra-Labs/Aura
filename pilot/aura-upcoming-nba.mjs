import { createWikipediaSportsEvent } from './aura-wikipedia-sports.mjs';

const hourMs = 60 * 60_000;
const timestamp = time => new Date(time).toISOString().replace('.000Z', 'Z');
const cell = line => /^\|[ \t]*(.*?)[ \t]*$/u.exec(line ?? '')?.[1];

function section(source, title, level) {
  const headings = [...source.matchAll(/^(={2,3})[ \t]*([^=\r\n]+?)[ \t]*\1[ \t]*\r?$/gmu)];
  const matches = headings.filter(heading => heading[1].length === level && heading[2].toLowerCase() === title);
  if (matches.length !== 1) return '';
  const heading = matches[0];
  const end = headings.find(next => next.index > heading.index && next[1].length <= level);
  return source.slice(heading.index + heading[0].length, end?.index);
}

function matchesOpponent(value, fixture) {
  const match = /^(@[ \t]+)?(?:\[\[([^|\]]+)\|([^\]]+)\]\]|([^\[\]]+))$/u.exec(value ?? '');
  if (!match || Boolean(match[1]) === fixture.watchedIsHome || (match[3] ?? match[4]) !== fixture.opponentLabel) return false;
  return !match[2] || match[2].replace('2026-27 ', '2026–27 ') === fixture.opponentArticle;
}

function parseRow(row) {
  const [header, number, date, opponent, score] = row.split(/\r?\n/u, 5);
  return {
    number: cell(number), date: cell(date), opponent: cell(opponent),
    result: /^\{\{Game-(won|lost)\}\}$/u.exec(header.trim())?.[1],
    score: /^\{\{NBA game\|id=([0-9]{10})\|pf=([1-9][0-9]*)\|pa=([1-9][0-9]*)\}\}$/u.exec(cell(score) ?? ''),
  };
}

export function replayNbaGame(wikitext, fixture) {
  const visible = wikitext.replace(/<!--[\s\S]*?-->/gu, '');
  const gameLog = section(visible, 'game log', 2);
  const season = section(gameLog, 'regular season', 3);
  const rows = season.split(/^\|-/gmu).slice(1).map(parseRow);
  const matching = rows.filter(row => row.number === String(fixture.gameNumber) || row.score?.[1] === fixture.nbaGameId ||
    (row.date === fixture.dateLabel && matchesOpponent(row.opponent, fixture)));
  if (matching.length !== 1) return null;
  const [row] = matching;
  if (row.number !== String(fixture.gameNumber) || row.date !== fixture.dateLabel || !matchesOpponent(row.opponent, fixture) ||
      row.score?.[1] !== fixture.nbaGameId || !row.result) return null;
  const pointsFor = Number(row.score[2]);
  const pointsAgainst = Number(row.score[3]);
  if (!Number.isSafeInteger(pointsFor) || !Number.isSafeInteger(pointsAgainst) || pointsFor === pointsAgainst ||
      (pointsFor > pointsAgainst) !== (row.result === 'won')) return null;
  const [homePoints, awayPoints] = fixture.watchedIsHome ? [pointsFor, pointsAgainst] : [pointsAgainst, pointsFor];
  return {
    verdict: homePoints > awayPoints ? 'yes' : 'no',
    displayValue: `${fixture.homeTeam} ${homePoints}–${awayPoints} ${fixture.awayTeam} (final)`,
  };
}

function nbaEvent(fixture, source) {
  const day = Date.parse(`${fixture.date}T00:00:00Z`);
  // The snapshot supplies a local date and game ID, with no exact tipoff. Lock before any local play.
  const closesAt = timestamp(day + 4.5 * hourMs);
  const minRevisionAt = timestamp(day + fixture.venueUtcOffsetHours * hourMs);
  const resolvesAfter = timestamp(day + 36 * hourMs);
  const captureThrough = timestamp(day + (36 + 7 * 24) * hourMs);
  return createWikipediaSportsEvent({
    id: `nba-${fixture.nbaGameId}`,
    leagueKey: 'nba',
    leagueLabel: 'NBA',
    question: `Will the ${fixture.homeTeam} beat the ${fixture.awayTeam} on ${fixture.dateLabel}?`,
    closesAt,
    resolvesAfter,
    captureThrough,
    source,
    fixture,
    parser: 'wikipedia-nba-season-final-v1',
    minRevisionAt,
    ruleText: `Yes if the ${fixture.homeTeam} have more points than the ${fixture.awayTeam} in the final score. ` +
      'Use the exact NBA game ID, local date and home/away matchup in the named English Wikipedia regular-season game log. ' +
      'Picks close before the local game day. Missing, postponed, moved or conflicting rows stay unresolved.',
    replay: wikitext => replayNbaGame(wikitext, fixture),
  });
}

// Upcoming fixture identities are from the pinned English Wikipedia revisions, licensed CC BY-SA 4.0.
export const nbaEvents = Object.freeze([
  nbaEvent({ date: '2026-12-12', dateLabel: 'December 12', gameNumber: 25, nbaGameId: '0022600345',
    homeTeam: 'Miami Heat', awayTeam: 'New York Knicks', watchedIsHome: false,
    opponentLabel: 'Miami', opponentArticle: '2026–27 Miami Heat season', venueUtcOffsetHours: 5 },
  { title: '2026–27 New York Knicks season', pageId: 83448167, revisionId: 1390866945,
    snapshotSha256: 'a30466f88d17fa7cfa49f1bf13ec9bce2f63207477db695b7e76ef03fc73b38a' }),
  nbaEvent({ date: '2026-12-13', dateLabel: 'December 13', gameNumber: 25, nbaGameId: '0022600349',
    homeTeam: 'Brooklyn Nets', awayTeam: 'Boston Celtics', watchedIsHome: false,
    opponentLabel: 'Brooklyn', opponentArticle: '2026–27 Brooklyn Nets season', venueUtcOffsetHours: 5 },
  { title: '2026–27 Boston Celtics season', pageId: 83208186, revisionId: 1390884832,
    snapshotSha256: '523804677f64110d1d86b5c5c9af7ab671d9c3372b5850db5c85ff352b7eaf40' }),
  nbaEvent({ date: '2026-12-14', dateLabel: 'December 14', gameNumber: 25, nbaGameId: '0022600365',
    homeTeam: 'Los Angeles Lakers', awayTeam: 'New Orleans Pelicans', watchedIsHome: true,
    opponentLabel: 'New Orleans', opponentArticle: '2026–27 New Orleans Pelicans season', venueUtcOffsetHours: 8 },
  { title: '2026–27 Los Angeles Lakers season', pageId: 83168322, revisionId: 1390872517,
    snapshotSha256: '485b9eb05206e0c395dc308c55578fdcf41164c7ed852efc51993678aa1253de' }),
]);
