import { createWikipediaSportsEvent } from './aura-wikipedia-sports.mjs';

const detroit = Object.freeze({
  title: '2026 Detroit Lions season',
  pageId: 81772703,
  revisionId: 1390835368,
  snapshotSha256: '35526199bc065c5fd8c14b6c8e36b8663fe15230da8725f700311460e89efd91',
});
const seattle = Object.freeze({
  title: '2026 Seattle Seahawks season',
  pageId: 82144233,
  revisionId: 1390444151,
  snapshotSha256: '5550c7ffe1ca7356485a5de6633ade3fa9e5305632e580c0af4b86b1e2ea7e80',
});

const hoursMs = 3_600_000;
const nflRecap = 'https://www.nfl.com/games/';
const months = ['January', 'February', 'March', 'April', 'May', 'June',
  'July', 'August', 'September', 'October', 'November', 'December'];
const tableFields = ['Week', 'Date', 'Time', 'Opponent', 'Result', 'Record', 'Venue', '(?:TV|Network)', 'Recap'];
const finalMarker = new Map([['{{Game-won}}', 'W'], ['{{Game-lost}}', 'L'], ['{{Game-tied}}', 'T']]);

function section(source, depth, title) {
  const headings = [...source.matchAll(/^(={2,6})[ \t]*([^=\n]+?)[ \t]*\1[ \t]*$/gmu)];
  const found = headings.filter(match => match[1].length === depth && match[2].toLowerCase() === title);
  if (found.length > 1) throw new Error(`Wikipedia NFL source contains ambiguous ${title} sections.`);
  if (!found.length) return null;
  const start = found[0].index + found[0][0].length;
  const following = headings.find(match => match.index > start && match[1].length <= depth);
  return source.slice(start, following?.index);
}

function scheduleTable(source) {
  const regularSeason = section(source.replace(/\r\n/gu, '\n').replace(/<!--[\s\S]*?-->/gu, ''), 2, 'regular season');
  const schedule = regularSeason && section(regularSeason, 3, 'schedule');
  if (!schedule) return null;
  const tables = [...schedule.matchAll(/^\{\|[^\n]*\n([\s\S]*?)^\|\}[ \t]*$/gmu)];
  const expected = tableFields.map(field => new RegExp(`(?:^!|\\|)[ \\t]*${field}${field === 'Time' ? '[ \\t]*\\(' : '$'}`, 'u'));
  const fixtures = tables.map(match => match[1]).filter(table => {
    const headers = table.split(/^\|-/mu, 1)[0].split('\n').filter(line => line.startsWith('!'));
    return headers.length === expected.length && headers.every((line, index) => expected[index].test(line.trim()));
  });
  if (fixtures.length > 1) throw new Error('Wikipedia NFL source contains multiple schedule tables.');
  return fixtures[0] ?? null;
}

function fixtureWeek(header) {
  const plain = /^![ \t]*(\d{1,2})$/u.exec(header);
  if (plain) return Number(plain[1]);
  const link = /^![ \t]*\[\[#Week (\d{1,2}): [^|]+\|(\d{1,2})\]\]$/u.exec(header);
  if (link && link[1] === link[2]) return Number(link[1]);
  return null;
}

function matchesDate(value, expected) {
  const link = /^\[\[[^|]+\|([^|]+)\]\]$/u.exec(value);
  const tooltip = /^\{\{dow tooltip\|([^|]+)\}\}$/iu.exec(value);
  const [year, month, day] = expected.split('-');
  const plain = link?.[1] ?? tooltip?.[1] ?? value;
  const dateName = `${months[Number(month) - 1]} ${Number(day)}`;
  return plain === dateName || plain === `${dateName}, ${year}`;
}

export function readNflScheduleRow(source, fixture) {
  const table = scheduleTable(source);
  if (!table) return null;
  const rows = table.split(/^\|-/mu).slice(1).map(row => row.split('\n').map(line => line.trim()));
  const matching = rows.filter(([, header]) => fixtureWeek(header ?? '') === fixture.week);
  if (matching.length > 1) throw new Error('Wikipedia NFL source contains conflicting rows for the locked week.');
  if (!matching.length) return null;
  const [marker, , ...lines] = matching[0];
  const cells = lines.filter(line => line.startsWith('|')).map(line => line.slice(1).trim());
  if (cells.length !== tableFields.length - 1) return null;
  const [date, , opponent, result, , , , recap] = cells;
  const prefix = fixture.site === 'away' ? 'at ' : '';
  const exactOpponent = `${prefix}[[${fixture.season} ${fixture.opponent} season|${fixture.opponent}]]`;
  if (!matchesDate(date, fixture.date) || opponent.replace(/'''/gu, '') !== exactOpponent) return null;
  return { marker, result, recap };
}

export function replayNflSchedule(source, fixture) {
  const row = readNflScheduleRow(source, fixture);
  const marker = finalMarker.get(row?.marker);
  if (!marker || row.recap !== `[${fixture.recapUrl} Recap]`) return null;
  const score = /^'''([WLT])''' ([0-9]{1,2})[–-]([0-9]{1,2})(?: (?:\{\{small\|\(OT\)\}\}|\(OT\)))?$/iu.exec(row.result);
  if (!score) throw new Error('Wikipedia NFL final score is malformed.');
  const teamPoints = Number(score[2]);
  const opponentPoints = Number(score[3]);
  const verdict = teamPoints > opponentPoints ? 'W' : teamPoints < opponentPoints ? 'L' : 'T';
  if (marker !== verdict || score[1].toUpperCase() !== verdict) {
    throw new Error('Wikipedia NFL final score disagrees with the result markers.');
  }
  return { verdict: verdict === 'W' ? 'yes' : 'no',
    displayValue: `${fixture.team} ${teamPoints}–${opponentPoints} ${fixture.opponent} (final)` };
}

function nflEvent(source, team, week, date, opponent, site, recapGame) {
  const day = Date.parse(`${date}T00:00:00Z`);
  const closesAt = new Date(day).toISOString();
  const resolvesAfter = new Date(day + 33 * hoursMs).toISOString();
  const captureThrough = new Date(day + (33 + 7 * 24) * hoursMs).toISOString();
  const fixture = Object.freeze({ season: 2026, team, week, date, opponent, site, recapUrl: `${nflRecap}${recapGame}` });
  return createWikipediaSportsEvent({
    id: `nfl-${recapGame}`,
    leagueKey: 'nfl',
    leagueLabel: 'NFL',
    question: `Will the ${team} beat the ${opponent} on ${date}?`,
    closesAt, resolvesAfter, captureThrough, source, fixture,
    ruleText: `Yes for a ${team} win. A loss or tie gives No. Compare the exact Week ${week} regular-season date, opponent and home or away assignment in the Wikipedia schedule. A final result marker and score must agree, and the row must link the agreed NFL recap. A changed date, missing result or disagreement stays unresolved.`,
    parser: 'wikipedia-nfl-team-schedule-v1',
    minRevisionAt: closesAt,
    replay: wikitext => replayNflSchedule(wikitext, fixture),
  });
}

export const nflEvents = Object.freeze([
  nflEvent(detroit, 'Detroit Lions', 14, '2026-12-13', 'Tennessee Titans', 'home', 'titans-at-lions-2026-reg-14'),
  nflEvent(seattle, 'Seattle Seahawks', 14, '2026-12-13', 'New York Giants', 'home', 'giants-at-seahawks-2026-reg-14'),
  nflEvent(seattle, 'Seattle Seahawks', 15, '2026-12-19', 'Philadelphia Eagles', 'away', 'seahawks-at-eagles-2026-reg-15'),
  nflEvent(detroit, 'Detroit Lions', 15, '2026-12-20', 'Minnesota Vikings', 'away', 'lions-at-vikings-2026-reg-15'),
  nflEvent(seattle, 'Seattle Seahawks', 16, '2026-12-25', 'Los Angeles Rams', 'home', 'rams-at-seahawks-2026-reg-16'),
  nflEvent(detroit, 'Detroit Lions', 16, '2026-12-28', 'New York Giants', 'home', 'giants-at-lions-2026-reg-16'),
  nflEvent(detroit, 'Detroit Lions', 17, '2027-01-03', 'Chicago Bears', 'away', 'lions-at-bears-2026-reg-17'),
  nflEvent(seattle, 'Seattle Seahawks', 17, '2027-01-03', 'Carolina Panthers', 'away', 'seahawks-at-panthers-2026-reg-17'),
]);
