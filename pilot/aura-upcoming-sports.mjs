import { openFootballFixtures, openFootballSchedule } from './aura-openfootball-fixtures.mjs';
import { additionalOpenFootballLeagues } from './aura-openfootball-leagues.mjs';

const ruleData = Object.freeze({
  parser: 'openfootball-full-time-v1',
  league: 'English Premier League 2026/27',
  stage: 'Matchday 15',
  date: '2026-12-12',
  localKickoff: '15:00',
  timezone: 'Europe/London',
  home: 'Liverpool FC',
  away: 'Leeds United FC',
  officialFixtureId: '129070',
  officialScheduleUrl: 'https://www.premierleague.com/en/match/129070',
  resultField: 'score.ft',
  criterion: 'home goals strictly greater than away goals',
  sourceLicense: 'CC0-1.0',
  sourceLicenseUrl: 'https://github.com/openfootball/football.json/blob/master/LICENSE.md',
  maxArchiveBytes: 262144,
});

const record = value => value !== null && typeof value === 'object' && !Array.isArray(value);
const goals = value => Number.isSafeInteger(value) && value >= 0 && !Object.is(value, -0);

function replayFullTime(bytes, rule) {
  if (!(bytes instanceof Uint8Array) || bytes.byteLength === 0 || bytes.byteLength > rule.maxArchiveBytes) {
    throw new Error('OpenFootball capture must be a nonempty UTF-8 JSON document of at most 256 KiB.');
  }
  const archive = JSON.parse(new TextDecoder('utf-8', { fatal: true }).decode(bytes));
  if (!record(archive) || archive.name !== rule.league || !Array.isArray(archive.matches) ||
      archive.matches.some(match => !record(match))) {
    throw new Error('OpenFootball capture does not match the committed league and fixture schema.');
  }

  const matches = archive.matches.filter(match => match.round === rule.stage &&
    match.team1 === rule.home && match.team2 === rule.away);
  if (matches.length > 1) throw new Error('The capture contains conflicting copies of the committed fixture.');
  const match = matches[0];
  if (!match || match.date !== rule.date || (rule.localKickoff !== undefined && match.time !== rule.localKickoff)) return null;
  if (Object.hasOwn(match, 'status') && match.status !== 'final') return null;
  if (match.score == null) return null;
  if (!record(match.score)) throw new Error('The fixture score is malformed.');
  if (match.score.ft == null) return null;
  const fullTime = match.score.ft;
  if (!Array.isArray(fullTime) || fullTime.length !== 2 || !fullTime.every(goals)) {
    throw new Error('The full-time result must contain two nonnegative integer scores.');
  }
  return fullTime;
}

function replay(bytes) {
  const result = replayFullTime(bytes, ruleData);
  if (result === null) return null;
  const [liverpool, leeds] = result;
  return {
    verdict: liverpool > leeds ? 'yes' : 'no',
    displayValue: `Liverpool ${liverpool}–${leeds} Leeds United (full time)`,
  };
}

export const sportsEvent = Object.freeze({
  id: 'liverpool-leeds-2026-12-12',
  category: 'Sports',
  leagueKey: 'epl',
  leagueLabel: 'Premier League',
  question: 'Will Liverpool beat Leeds United in their December 12 Premier League match?',
  sourceLabel: 'OpenFootball community dataset · Premier League 2026/27',
  sourceUrl: 'https://raw.githubusercontent.com/openfootball/football.json/master/2026-27/en.1.json',
  closesAt: '2026-12-12T15:00:00Z',
  resolvesAfter: '2026-12-12T18:00:00Z',
  captureThrough: '2026-12-19T18:00:00Z',
  rule: 'Yes if Liverpool scores more goals than Leeds United in the full-time score. A Leeds win or draw gives No. Use only the OpenFootball full-time score for the December 12, 15:00 GMT Matchday 15 fixture. A missing, postponed or rescheduled match stays unresolved.',
  ruleData,
  replay,
});

const dayMs = 86_400_000;
const minutesMs = 60_000;
const clubName = name => name.replace(/ (?:AFC|FC)$/u, '');
const clubSlug = name => name.toLowerCase().replace(/[^a-z0-9]+/gu, '-');
const utcTimestamp = time => new Date(time).toISOString().replace('.000Z', 'Z');

function createFootballEvent(fixture, { prefix, label, timezone, schedule }) {
  const { round, date, home, away } = fixture;
  const homeName = clubName(home);
  const awayName = clubName(away);
  const dayStart = Date.parse(`${date}T00:00:00Z`);
  // The fixture snapshots commit the local date only, so keep entry ahead of local midnight year-round.
  const english = prefix === 'epl';
  const leadMinutes = english ? (['01', '02', '11', '12'].includes(date.slice(5, 7)) ? 0 : 90) : 150;
  const closesAt = utcTimestamp(dayStart - leadMinutes * minutesMs);
  const dateBasis = english ? 'London' : timezone;
  const rule = Object.freeze({
    parser: 'openfootball-dated-full-time-v1',
    league: schedule.league,
    stage: round,
    date,
    timezone,
    home,
    away,
    resultField: 'score.ft',
    criterion: ruleData.criterion,
    scheduleSnapshotUrl: schedule.snapshotUrl,
    scheduleSnapshotSha256: schedule.snapshotSha256,
    sourceLicense: schedule.license,
    sourceLicenseUrl: schedule.licenseUrl,
    maxArchiveBytes: ruleData.maxArchiveBytes,
  });
  return Object.freeze({
    id: `${prefix}-${date}-${clubSlug(home)}-${clubSlug(away)}`,
    category: 'Sports',
    leagueKey: prefix,
    leagueLabel: label,
    question: `Will ${homeName} beat ${awayName} on ${date}?`,
    sourceLabel: `OpenFootball community dataset · ${label} 2026/27`,
    sourceUrl: schedule.resultsUrl,
    closesAt,
    resolvesAfter: utcTimestamp(dayStart + dayMs),
    captureThrough: utcTimestamp(dayStart + 8 * dayMs),
    rule: `Yes if ${homeName} wins the full-time score. A draw or ${awayName} win gives No. Use OpenFootball’s score for the exact ${round} fixture dated ${date} in ${dateBasis}. Picks close before the day’s play. A changed date, missing or ambiguous score, or nonfinal status stays unresolved.`,
    ruleData: rule,
    replay(bytes) {
      const result = replayFullTime(bytes, rule);
      if (result === null) return null;
      const [homeGoals, awayGoals] = result;
      return { verdict: homeGoals > awayGoals ? 'yes' : 'no', displayValue: `${homeName} ${homeGoals}–${awayGoals} ${awayName} (full time)` };
    },
  });
}

const premierLeague = { prefix: 'epl', label: 'Premier League', timezone: 'Europe/London',
  schedule: openFootballSchedule, fixtures: openFootballFixtures };

export const openFootballEvents = Object.freeze([premierLeague, ...additionalOpenFootballLeagues]
  .flatMap(league => league.fixtures.map(fixture => createFootballEvent(fixture, league))));
