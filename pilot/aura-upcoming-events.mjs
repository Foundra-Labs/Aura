import { civicsEvent } from './aura-upcoming-civics.mjs';
import { openFootballEvents, sportsEvent } from './aura-upcoming-sports.mjs';
import { formulaOneEvents } from './aura-f1db-events.mjs';
import { nflEvents } from './aura-upcoming-nfl.mjs';
import { nbaEvents } from './aura-upcoming-nba.mjs';
import { nhlEvents } from './aura-upcoming-nhl.mjs';
import { mmaEvents } from './aura-upcoming-mma.mjs';
import { weatherEvent } from './aura-upcoming-weather.mjs';
import { pancEventForDate } from './aura-rolling-weather.mjs';
import { usgsEventForDate } from './aura-rolling-usgs.mjs';
import { blsEventForDate } from './aura-rolling-bls.mjs';
import { spaceEventForDate } from './aura-rolling-space.mjs';
import { findStateWeatherEvent, stateWeatherDue, stateWeatherPicks } from './aura-state-weather.mjs';

export const upcomingEvents = [sportsEvent, weatherEvent, civicsEvent];

const dayMs = 86_400_000;
const sportsWindowMs = 14 * dayMs;
const motorWindowMs = 120 * dayMs;
const mmaWindowMs = 60 * dayMs;
const scheduledSports = [...openFootballEvents, ...formulaOneEvents, ...nflEvents, ...nbaEvents, ...nhlEvents, ...mmaEvents];
const sportsLookAhead = new Map([['formula-1', motorWindowMs], ['mma', mmaWindowMs]]);
const leagueFixtureById = new Map(scheduledSports.map(event => [event.id, event]));
const families = [
  { prefix: 'panc-daily-', first: '2026-12-15', last: '2026-12-19', ahead: 6, history: 7, build: pancEventForDate },
  { prefix: 'usgs-weekly-', first: '2026-12-21', ahead: 15, history: 23, weekday: 1, build: usgsEventForDate },
  { prefix: 'bls-cpi-', first: '2027-01-13', ahead: 45, history: 10, build: blsEventForDate },
  { prefix: 'space-kp-', first: '2026-12-13', ahead: 4, history: 5, build: spaceEventForDate },
];

function utcDate(time) {
  return new Date(time).toISOString().slice(0, 10);
}

function eventForDate(family, day) {
  return day >= family.first && (!family.last || day <= family.last) &&
    (family.weekday === undefined || new Date(day).getUTCDay() === family.weekday)
    ? family.build(day) : null;
}

export function findUpcomingEvent(id) {
  const known = upcomingEvents.find(event => event.id === id) ?? leagueFixtureById.get(id);
  if (known) return known;
  if (typeof id !== 'string') return null;
  if (id.startsWith('weather-us-')) return findStateWeatherEvent(id);
  for (const family of families) {
    if (!id.startsWith(family.prefix)) continue;
    const day = id.slice(family.prefix.length);
    const time = Date.parse(day);
    if (!/^20\d{2}-\d{2}-\d{2}$/.test(day) || !Number.isFinite(time) || utcDate(time) !== day) return null;
    const event = eventForDate(family, day);
    return event?.id === id ? event : null;
  }
  return null;
}

function windowEvents(family, now, from, through) {
  const today = Math.floor(now / dayMs) * dayMs;
  const events = [];
  for (let offset = from; offset <= through; offset++) {
    const event = eventForDate(family, utcDate(today + offset * dayMs));
    if (event) events.push(event);
  }
  return events;
}

export function upcomingPickEvents(now = Date.now()) {
  const rolling = families.flatMap(family => {
    const events = windowEvents(family, now, -family.history, family.ahead);
    const open = events.filter(event => now < Date.parse(event.closesAt));
    const recent = events.filter(event => now >= Date.parse(event.closesAt)).slice(-1);
    return [...open, ...recent];
  });
  const leaguePicks = scheduledSports.filter(event => {
    const distance = Date.parse(event.closesAt) - now;
    const lookAhead = sportsLookAhead.get(event.leagueKey) ?? sportsWindowMs;
    return distance >= -sportsWindowMs && distance <= lookAhead;
  });
  const events = [...upcomingEvents, ...leaguePicks, ...rolling, ...stateWeatherPicks(now)];
  const open = events.filter(event => now < Date.parse(event.closesAt)).sort((left, right) =>
    Date.parse(left.closesAt) - Date.parse(right.closesAt));
  const closed = events.filter(event => now >= Date.parse(event.closesAt)).sort((left, right) =>
    Date.parse(right.closesAt) - Date.parse(left.closesAt));
  return [...open, ...closed];
}

export function collectableUpcomingEvents(now = Date.now()) {
  const due = families.flatMap(family => windowEvents(family, now, -family.history, 0))
    .filter(event => now >= Date.parse(event.resolvesAfter) && now <= Date.parse(event.captureThrough));
  const leagueDue = scheduledSports.filter(event => now >= Date.parse(event.resolvesAfter) &&
    now <= Date.parse(event.captureThrough));
  return [...upcomingEvents, ...leagueDue, ...due, ...stateWeatherDue(now)];
}
