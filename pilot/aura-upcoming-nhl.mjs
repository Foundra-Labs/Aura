import { createWikipediaSportsEvent } from './aura-wikipedia-sports.mjs';

const boston = Object.freeze({
  title: '2026–27 Boston Bruins season',
  pageId: 84210376,
  revisionId: 1390479529,
  snapshotSha256: 'd10bf1d5095047e30bd5d6f9a0f316422f873d0e5488afcfbf703bcb2c0614a4',
});
const florida = Object.freeze({
  title: '2026–27 Florida Panthers season',
  pageId: 84210404,
  revisionId: 1390479301,
  snapshotSha256: '7405add2d749ecfe9036742f6b8cf94f1df6b3085e265cb82d936a8110b7e6f8',
});
const scheduledGames = [
  [boston, 'BOS', 'Boston Bruins', 'Boston', 'CAR', 'Carolina Hurricanes', 'Carolina',
    '2026020527', '2026-12-13', '2026-12-13T18:00:00Z'],
  [boston, 'BOS', 'Boston Bruins', 'Boston', 'NJD', 'New Jersey Devils', 'New Jersey',
    '2026020567', '2026-12-19', '2026-12-19T17:00:00Z'],
  [florida, 'CGY', 'Calgary Flames', 'Calgary', 'FLA', 'Florida Panthers', 'Florida',
    '2026020568', '2026-12-19', '2026-12-19T18:00:00Z'],
];
const gameLink = /\|\s*url\s*=\s*(https:\/\/www\.nhl\.com\/gamecenter\/[a-z]{3}-vs-[a-z]{3}\/20[0-9]{2}\/[0-9]{2}\/[0-9]{2}\/[0-9]{10})(?=\s*(?:\||\}\}))/gu;
const labelDate = new Intl.DateTimeFormat('en-US', { timeZone: 'UTC', month: 'long', day: 'numeric' });
const iso = ms => new Date(ms).toISOString().replace('.000Z', 'Z');
const teamPage = team => `2026–27 ${team} season`;

function teamMatches(text, label, team) {
  return text === label || text === `[[${teamPage(team)}|${label}]]`;
}

export function replayNhlGame(wikitext, fixture) {
  if (typeof wikitext !== 'string' || wikitext.length > 256 * 1024) {
    throw new Error('Expected bounded NHL team game-log wikitext.');
  }

  const rows = wikitext.replace(/<!--[\s\S]*?(?:-->|$)/gu, '').split(/\r?\n/u)
    .filter(line => /^\|\s*[0-9]{1,2}\s*\|\|/u.test(line) &&
      [...line.matchAll(gameLink)].some(link => link[1] === fixture.gamecenterUrl));
  if (rows.length > 1) throw new Error('The NHL game log has conflicting rows for the committed game.');
  if (rows.length === 0) return null;
  const row = rows[0].slice(1).split('||').map(cell => cell.trim());
  if (row.length !== 11 || row[1] !== fixture.localDateLabel ||
      !teamMatches(row[2], fixture.awayLabel, fixture.away) ||
      !teamMatches(row[4], fixture.homeLabel, fixture.home)) return null;
  if ([...row[10].matchAll(gameLink)].length !== 1) return null;

  const score = /^(0|[1-9][0-9]?)\s*[-–]\s*(0|[1-9][0-9]?)$/u.exec(row[3]);
  const completed = /^(0|[1-9][0-9]?)\s*[-–]\s*(0|[1-9][0-9]?)\s*[-–]\s*(0|[1-9][0-9]?)$/u.exec(row[8]);
  if (!score || !completed || score[1] === score[2] || !/^(0|[1-9][0-9]{0,2})$/u.test(row[9]) ||
      !['', 'OT', 'SO'].includes(row[5])) return null;
  const gameNumber = Number(row[0]);
  const [, wins, losses, overtimeLosses] = completed.map(Number);
  if (gameNumber === 0 || wins + losses + overtimeLosses !== gameNumber ||
      wins * 2 + overtimeLosses !== Number(row[9])) return null;

  const [, awayGoals, homeGoals] = score.map(Number);
  return {
    verdict: homeGoals > awayGoals ? 'yes' : 'no',
    displayValue: `${fixture.awayLabel} ${awayGoals}–${homeGoals} ${fixture.homeLabel} (final${row[5] ? ' ' + row[5] : ''})`,
  };
}

function makeEvent([source, awayCode, away, awayLabel, homeCode, home, homeLabel, gameId, localDate, startTimeUtc]) {
  const gamecenterUrl = `https://www.nhl.com/gamecenter/${awayCode.toLowerCase()}-vs-${homeCode.toLowerCase()}/${localDate.replaceAll('-', '/')}/${gameId}`;
  const localDateLabel = labelDate.format(new Date(`${localDate}T12:00:00Z`));
  const localMidnight = Date.parse(`${localDate}T05:00:00Z`);
  const fixture = Object.freeze({
    season: '2026–27',
    sport: 'ice hockey',
    gameType: 'regular season',
    rule: 'Home team wins the final score, including overtime or shootout',
    gameId, localDate, localDateLabel, startTimeUtc, awayCode, away, awayLabel, homeCode, home, homeLabel,
    gamecenterUrl,
  });
  return createWikipediaSportsEvent({
    id: `nhl-${awayCode.toLowerCase()}-${homeCode.toLowerCase()}-${localDate}`,
    leagueKey: 'nhl',
    leagueLabel: 'NHL',
    question: `Will the ${home} beat the ${away} on ${localDateLabel}?`,
    closesAt: iso(localMidnight),
    resolvesAfter: iso(localMidnight + 86_400_000),
    captureThrough: iso(localMidnight + 8 * 86_400_000),
    minRevisionAt: startTimeUtc,
    source,
    fixture,
    parser: 'wikipedia-nhl-team-game-log/v1',
    ruleText: `Yes if ${homeLabel} wins the exact ${localDateLabel} regular-season game in the cited Wikipedia team game log, including overtime or a shootout. ${awayLabel} winning gives No. A moved, unfinished, ambiguous or unverifiable game remains unresolved.`,
    replay: wikitext => replayNhlGame(wikitext, fixture),
  });
}

export const nhlEvents = Object.freeze(scheduledGames.map(makeEvent));
