import { createWikipediaSportsEvent } from './aura-wikipedia-sports.mjs';

const parser = 'wikipedia-mma-bout/v1';
const articleLink = /^\[\[([^\[\]|#]+)(?:\|[^\[\]|]+)?\]\](?:[ \t]+\((?:c|ic)\))?$/iu;
const finalMethod = /^(?:Decision|KO|TKO|Submission|Technical Submission|DQ|Disqualification)(?:[ \t]+\([^()\r\n]*\))*$/iu;
const unresolvedMethod = /\b(?:draw|no[ -]+contest|overturned|void|canceled|cancelled|postponed|pending)\b/iu;

function articleTitle(value) {
  return articleLink.exec(value.trim())?.[1].trim().replaceAll('_', ' ');
}

function eventHeader(wikitext, fixture) {
  const header = [...wikitext.matchAll(/^\{\{Infobox MMA event[ \t]*\n([\s\S]*?)^\}\}[ \t]*$/gimu)];
  if (header.length !== 1) return false;
  const fields = header[0][1];
  const names = [...fields.matchAll(/^\|[ \t]*name[ \t]*=[ \t]*(.+)$/gmu)];
  const dates = [...fields.matchAll(/^\|[ \t]*date[ \t]*=[ \t]*(.*)$/gimu)];
  const venues = [...fields.matchAll(/^\|[ \t]*venue[ \t]*=[ \t]*(.+)$/gmu)];
  if (names.length !== 1 || dates.length !== 1 || venues.length !== 1) return false;
  const name = names[0][1].trim();
  const date = /^\{\{start date\|(\d{4})\|(\d{1,2})\|(\d{1,2})\}\}$/iu.exec(dates[0][1].trim());
  if (!date) return false;
  const [, year, month, day] = date;
  return (name === fixture.eventName || name.startsWith(`${fixture.eventName}:`)) &&
    `${year}-${month.padStart(2, '0')}-${day.padStart(2, '0')}` === fixture.date &&
    articleTitle(venues[0][1]) === fixture.venue;
}

function exactBout(content, fixture, section) {
  const wikitext = content.replace(/<!--[\s\S]*?-->/gu, '').replaceAll('\r\n', '\n');
  if (!eventHeader(wikitext, fixture)) return null;
  const headings = [...wikitext.matchAll(/^==[ \t]*([^=\n]+?)[ \t]*==[ \t]*$/gmu)];
  const sections = headings.filter(heading => heading[1] === section);
  if (sections.length !== 1) return null;
  const current = sections[0];
  const next = headings[headings.indexOf(current) + 1];
  const body = wikitext.slice(current.index + current[0].length, next?.index);
  const bouts = [...body.matchAll(/^\{\{MMAevent bout[ \t]*\n([\s\S]*?)^\}\}[ \t]*$/gmu)];
  const matches = bouts.map(bout => {
    const lines = bout[1].split('\n');
    return {
      fields: lines.slice(0, 7).map(line => line.startsWith('|') ? line.slice(1).trim() : undefined),
      notes: lines.slice(7).join('\n'),
    };
  }).filter(({ fields: [, first, , second] }) => {
    if (!first || !second) return false;
    return (articleTitle(first) === fixture.predictedFighter && articleTitle(second) === fixture.opponentFighter) ||
      (articleTitle(first) === fixture.opponentFighter && articleTitle(second) === fixture.predictedFighter);
  });
  const [match] = matches;
  return matches.length === 1 && match.fields.length === 7 &&
    match.fields.every(field => field !== undefined) ? match : null;
}

export function isMmaBoutScheduled(wikitext, fixture) {
  const bout = exactBout(wikitext, fixture, 'Fight card');
  return Boolean(bout && bout.fields[2] === 'vs.' && bout.fields.slice(4).every(field => field === ''));
}

export function replayMmaBout(wikitext, fixture) {
  const bout = exactBout(wikitext, fixture, 'Results');
  if (!bout) return null;
  const [, winner, relation, , method, round, elapsed] = bout.fields;
  if (relation !== 'def.' || unresolvedMethod.test(method) || unresolvedMethod.test(bout.notes) || !finalMethod.test(method) ||
      !/^[1-5]$/u.test(round) || !/^(?:[0-4]:[0-5]\d|5:00)$/u.test(elapsed)) return null;
  const verdict = articleTitle(winner) === fixture.predictedFighter ? 'yes' : 'no';
  const winnerName = verdict === 'yes' ? fixture.predictedFighterName : fixture.opponentFighterName;
  return { verdict, displayValue: `${winnerName} won by ${method}` };
}

const cards = [
  {
    eventName: 'UFC 335', date: '2026-12-12', timezone: 'America/Los_Angeles', venue: 'T-Mobile Arena',
    source: { title: 'UFC 335', pageId: 84043308, revisionId: 1390204301,
      snapshotSha256: 'e59928e2e205ee716d0055bc84f6346571d0ada17b5b641a189f077f71fd400a' },
    closesAt: '2026-12-12T08:00:00Z', minRevisionAt: '2026-12-13T02:00:00Z',
    resolvesAfter: '2026-12-14T08:00:00Z', captureThrough: '2026-12-21T08:00:00Z',
    bouts: [
      ['oliveira-lopes', 'Charles Oliveira', 27167974, 'Charles Oliveira', 'Diego Lopes (fighter)', 76012888, 'Diego Lopes'],
      ['pereira-pavlovich', 'Alex Pereira', 42031348, 'Alex Pereira', 'Sergei Pavlovich', 62166681, 'Sergei Pavlovich'],
    ],
  },
  {
    eventName: 'UFC 336', date: '2027-01-30', timezone: 'America/Toronto', venue: 'Scotiabank Arena',
    source: { title: 'UFC 336', pageId: 84550271, revisionId: 1390788046,
      snapshotSha256: 'a9ffbe66637a3c4c51ab40bb50c5ae03ed69118cc72a9cb01503a53e8dca71f5' },
    closesAt: '2027-01-30T05:00:00Z', minRevisionAt: '2027-01-30T23:00:00Z',
    resolvesAfter: '2027-02-01T05:00:00Z', captureThrough: '2027-02-08T05:00:00Z',
    bouts: [
      ['van-kape', 'Joshua Van', 78781693, 'Joshua Van', 'Manel Kape', 63747886, 'Manel Kape'],
      ['prates-morales', 'Carlos Prates', 78357252, 'Carlos Prates', 'Michael Morales (fighter)', 76567856, 'Michael Morales'],
    ],
  },
];

export const mmaEvents = Object.freeze(cards.flatMap(card => card.bouts.map(bout => {
  const [slug, predictedFighter, predictedFighterPageId, predictedFighterName,
    opponentFighter, opponentFighterPageId, opponentFighterName] = bout;
  const fixture = Object.freeze({ eventName: card.eventName, date: card.date, timezone: card.timezone, venue: card.venue,
    predictedFighter, predictedFighterPageId, predictedFighterName,
    opponentFighter, opponentFighterPageId, opponentFighterName });
  return createWikipediaSportsEvent({
    id: `mma-${card.date}-${slug}`, leagueKey: 'mma', leagueLabel: 'MMA',
    question: `Will ${predictedFighterName} beat ${opponentFighterName} at ${card.eventName} on ${card.date}?`,
    closesAt: card.closesAt, resolvesAfter: card.resolvesAfter, captureThrough: card.captureThrough,
    minRevisionAt: card.minRevisionAt, source: card.source, fixture, parser,
    ruleText: `Yes if the English Wikipedia Results table for ${card.eventName} on ${card.date} at ${card.venue} records ${predictedFighterName} defeating ${opponentFighterName}. No if it records ${opponentFighterName} defeating ${predictedFighterName}. Only a clear result with both original fighters counts. A draw, no contest, changed date or venue, replacement, cancellation, or missing final result leaves the pick unresolved. Picks close at the start of fight day in the venue’s time zone.`,
    replay: wikitext => replayMmaBout(wikitext, fixture),
  });
})));
