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

function replay(bytes) {
  if (!(bytes instanceof Uint8Array) || bytes.byteLength === 0 || bytes.byteLength > ruleData.maxArchiveBytes) {
    throw new Error('OpenFootball capture must be a nonempty UTF-8 JSON document of at most 256 KiB.');
  }
  const archive = JSON.parse(new TextDecoder('utf-8', { fatal: true }).decode(bytes));
  if (!record(archive) || archive.name !== ruleData.league || !Array.isArray(archive.matches) ||
      archive.matches.some(match => !record(match))) {
    throw new Error('OpenFootball capture does not match the committed league and fixture schema.');
  }

  const matches = archive.matches.filter(match => match.round === ruleData.stage &&
    match.team1 === ruleData.home && match.team2 === ruleData.away);
  if (matches.length > 1) throw new Error('The capture contains conflicting copies of the committed fixture.');
  const match = matches[0];
  if (!match || match.date !== ruleData.date || match.time !== ruleData.localKickoff) return null;
  if (Object.hasOwn(match, 'status') && match.status !== 'final') return null;
  if (match.score == null) return null;
  if (!record(match.score)) throw new Error('The fixture score is malformed.');
  if (match.score.ft == null) return null;
  const fullTime = match.score.ft;
  if (!Array.isArray(fullTime) || fullTime.length !== 2 || !fullTime.every(goals)) {
    throw new Error('The full-time result must contain two nonnegative integer scores.');
  }
  const [liverpool, leeds] = fullTime;
  return {
    verdict: liverpool > leeds ? 'yes' : 'no',
    displayValue: `Liverpool ${liverpool}–${leeds} Leeds United (full time)`,
  };
}

export const sportsEvent = Object.freeze({
  id: 'liverpool-leeds-2026-12-12',
  category: 'Sports',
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
