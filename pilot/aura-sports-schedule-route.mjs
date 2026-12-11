import { categories as sportsCategories } from './aura-sports-categories.mjs';

export const sportsSchedulePath = '/api/sports-schedule';

const statuses = new Set(['ok', 'partial', 'unavailable']);
const warningCode = /^(?:development_feed_limit|unusable_rows|invalid_response|network_error|http_[1-5]\d\d)$/;
const headers = { 'Cache-Control': 'no-store', 'X-Content-Type-Options': 'nosniff' };

function utcInstant(value) {
  if (typeof value !== 'string' || !/^\d{4}-\d\d-\d\dT\d\d:\d\d:\d\d\.\d{3}Z$/.test(value)) return false;
  const epoch = Date.parse(value);
  return Number.isFinite(epoch) && new Date(epoch).toISOString() === value;
}

function displayText(value, maxLength) {
  return typeof value === 'string' && value.length <= maxLength && value.trim().length > 0 &&
    !/[\x00-\x1f\x7f]/.test(value);
}

function checkedCategory(category, known, asOf, mode) {
  if (!category || category.id !== known.id || category.label !== known.label ||
      !Array.isArray(category.feeds) || category.feeds.length !== known.leagues.length ||
      !Array.isArray(category.events) || category.events.length > 20) return null;

  const permittedLeagues = new Set();
  const feeds = [];
  for (const [index, feed] of category.feeds.entries()) {
    const [leagueId, leagueLabel] = known.leagues[index];
    if (!feed || feed.leagueId !== leagueId || !displayText(feed.label, 100) || !statuses.has(feed.status) ||
        !Array.isArray(feed.warnings) || feed.warnings.length > 3 ||
        !feed.warnings.every(w => typeof w === 'string' && warningCode.test(w)) ||
        (feed.status === 'ok') !== (feed.warnings.length === 0) ||
        (mode === 'production' && feed.warnings.includes('development_feed_limit'))) return null;
    if (feed.status !== 'unavailable') permittedLeagues.add(feed.leagueId);
    feeds.push({ leagueId: feed.leagueId, label: leagueLabel, status: feed.status, warnings: [...feed.warnings] });
  }
  const status = feeds.every(f => f.status === 'ok') ? 'ok' :
    permittedLeagues.size === 0 ? 'unavailable' : 'partial';
  if (category.status !== status) return null;

  const events = [];
  const ids = new Set();
  for (const event of category.events) {
    const idMatch = typeof event?.id === 'string' && /^thesportsdb:(\d+):(\d+)$/.exec(event.id);
    if (!idMatch || !permittedLeagues.has(idMatch[1]) || ids.has(event.id) ||
        !displayText(event.title, 512) || !utcInstant(event.startUtc) || event.startUtc <= asOf) return null;
    const prev = events.at(-1);
    if (prev && (prev.startUtc > event.startUtc || (prev.startUtc === event.startUtc && prev.id > event.id))) return null;
    ids.add(event.id);
    events.push({ id: event.id, title: event.title, startUtc: event.startUtc });
  }
  return { id: category.id, label: category.label, status, events, feeds };
}

function publicBoard(value, allowDevelopment) {
  if (!value || value.schemaVersion !== 1 || value.source !== 'TheSportsDB' || value.limit !== 20 ||
      value.ranking !== 'upcoming_start_then_id' || !utcInstant(value.asOf) ||
      (value.mode !== 'production' && !(allowDevelopment === true && value.mode === 'development')) ||
      !Array.isArray(value.categories) || value.categories.length !== sportsCategories.length) return null;
  const categories = value.categories.map((category, index) =>
    checkedCategory(category, sportsCategories[index], value.asOf, value.mode));
  if (categories.some(c => !c) || categories.every(c => c.status === 'unavailable')) return null;
  return { schemaVersion: 1, asOf: value.asOf, source: value.source, mode: value.mode,
    ranking: value.ranking, limit: value.limit, categories };
}

// Both the Node server and the edge worker supply a reader for their own snapshot store.
export async function serveSportsSchedule(request, readSnapshot, { allowDevelopment = false } = {}) {
  const url = new URL(request.url);
  if (url.pathname !== sportsSchedulePath) return Response.json({ error: 'Not found.' }, { status: 404, headers });
  if (request.method !== 'GET') return Response.json({ error: 'Use GET.' },
    { status: 405, headers: { ...headers, Allow: 'GET' } });
  if (url.search || url.href.split('#')[0].endsWith('?')) {
    return Response.json({ error: 'This endpoint does not accept query parameters.' }, { status: 400, headers });
  }
  try {
    const snapshot = publicBoard(await readSnapshot(), allowDevelopment);
    if (snapshot) return Response.json(snapshot, { headers });
  } catch {
    // Storage errors may contain private details. Use the same public response as a missing snapshot.
  }
  return Response.json({ error: 'The sports schedule is unavailable.' }, { status: 503, headers });
}

