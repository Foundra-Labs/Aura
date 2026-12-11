import { categories } from './aura-sports-categories.mjs';
export { categories };

import { mkdir, rename, rm, writeFile } from 'node:fs/promises';
import { randomUUID } from 'node:crypto';
import { basename, dirname, join, resolve } from 'node:path';
import { setTimeout as sleep } from 'node:timers/promises';
import { pathToFileURL } from 'node:url';

// This schedule is discovery metadata. It never supplies outcomes or settlement evidence.
const provider = 'TheSportsDB';
const limit = 20;

const upcoming = new Set(['', 'ns', 'not started', 'notstarted', 'scheduled', 'upcoming', 'fixture']);
const confirmedOut = new Set(['cancelled', 'canceled', 'canc', 'postponed', 'pst', 'tbd', 'time tbd',
  'abandoned', 'suspended', 'finished', 'match finished', 'ft', 'aet', 'final', 'awarded',
  'live', 'in progress', 'in play', 'inplay', 'half time', 'ht', 'pen']);
const isoClock = /^(\d{4})-(\d{2})-(\d{2})[T ](\d{2}):(\d{2})(?::(\d{2})(?:\.(\d{1,3}))?)?(Z|[+-]\d{2}:?\d{2})$/i;

function utcInstant(text) {
  const m = typeof text === 'string' && isoClock.exec(text);
  if (!m) return null;
  const [, year, month, day, hour, minute, second = '00', fraction = '', zone] = m;
  if (+year < 1000 || +month < 1 || +month > 12 || +day < 1 ||
      +day > new Date(Date.UTC(+year, +month, 0)).getUTCDate() ||
      +hour > 23 || +minute > 59 || +second > 59) return null;
  if (zone.toUpperCase() !== 'Z') {
    const offset = zone.slice(1).replace(':', '');
    if (+offset.slice(0, 2) > 14 || +offset.slice(2) > 59 ||
        (offset.startsWith('14') && !offset.endsWith('00'))) return null;
  }
  const time = Date.parse(year + '-' + month + '-' + day + 'T' + hour + ':' + minute + ':' +
    second + '.' + fraction.padEnd(3, '0') + zone.toUpperCase());
  return Number.isFinite(time) ? new Date(time).toISOString() : null;
}

function startTime(row) {
  // Primary timestamp has an explicit offset. The provider defines dateEvent + strTime as UTC;
  // dateEventLocal/strTimeLocal are venue-local and cannot substitute for missing UTC fields.
  if (row.strTimestamp && /(?:Z|[+-]\d{2}:?\d{2})$/i.test(row.strTimestamp)) {
    return utcInstant(row.strTimestamp);
  }
  const clock = String(row.strTime ?? '');
  const zone = /(?:Z|[+-]\d{2}:?\d{2})$/i.test(clock) ? '' : 'Z';
  return utcInstant(String(row.dateEvent ?? '') + 'T' + clock + zone);
}

function compare(left, right) {
  return left < right ? -1 : left > right ? 1 : 0;
}

function parseRows(rows, leagueId, asOf, development) {
  let discarded = 0;
  let accountedFor = 0;
  const accepted = new Map();
  const conflicts = new Set();
  for (const row of rows) {
    if (!row || String(row.idLeague) !== leagueId || !/^\d+$/.test(String(row.idEvent))) {
      discarded++;
      continue;
    }
    const state = String(row.strStatus ?? '').trim().toLowerCase();
    if (/^(yes|true|1)$/i.test(String(row.strPostponed ?? '').trim()) || confirmedOut.has(state)) {
      accountedFor++;
      continue;
    }
    if (!upcoming.has(state)) {
      discarded++;
      continue;
    }
    const startUtc = startTime(row);
    const title = typeof row.strEvent === 'string' ? row.strEvent.trim() : '';
    if (!startUtc || !title || title.length > 512 || /[\x00-\x1f\x7f]/.test(title)) {
      discarded++;
      continue;
    }
    accountedFor++;
    if (startUtc <= asOf) continue;
    const id = 'thesportsdb:' + leagueId + ':' + row.idEvent;
    const previous = accepted.get(id);
    if (previous && (previous.startUtc !== startUtc || previous.title !== title)) conflicts.add(id);
    accepted.set(id, { id, title, startUtc });
  }
  for (const id of conflicts) accepted.delete(id);
  const warnings = [];
  if (development && rows.length >= 1) warnings.push('development_feed_limit');
  if (discarded || conflicts.size) warnings.push('unusable_rows');
  if (rows.length > 0 && accountedFor === 0) {
    return { status: 'unavailable', warnings, events: [] };
  }
  return { status: warnings.length ? 'partial' : 'ok', warnings, events: [...accepted.values()] };
}

function retryDelay(header, status) {
  const fallback = status === 429 ? 60_000 : 400;
  if (!header) return fallback;
  const seconds = /^[0-9]+$/.test(header) ? Number(header) : NaN;
  const delay = Number.isFinite(seconds) ? seconds * 1000 : Date.parse(header) - Date.now();
  return Number.isFinite(delay) ? Math.max(0, delay) : fallback;
}

async function requestLeague(leagueId, options) {
  const { apiKey, fetchImpl, wait, rateLimit } = options;
  if (rateLimit.paused) return { error: 'http_429' };
  const url = new URL('https://www.thesportsdb.com/api/v1/json/' + encodeURIComponent(apiKey) + '/eventsnextleague.php');
  url.searchParams.set('id', leagueId);
  for (let attempt = 0; attempt < 2; attempt++) {
    let reason = 'network_error';
    let delay = 400;
    try {
      const res = await fetchImpl(url, { headers: { accept: 'application/json' },
        redirect: 'error', signal: AbortSignal.timeout(6000) });
      if (res.ok) {
        let payload;
        try {
          payload = await res.json();
        } catch (error) {
          if (error instanceof SyntaxError) return { error: 'invalid_response' };
          throw error;
        }
        if (!payload || Object.hasOwn(payload, 'error') || Object.hasOwn(payload, 'message') ||
            (payload.events !== null && !Array.isArray(payload.events))) {
          return { error: 'invalid_response' };
        }
        return { rows: payload.events ?? [] };
      }
      reason = 'http_' + res.status;
      delay = retryDelay(res.headers.get('retry-after'), res.status);
      await res.body?.cancel();
      if (res.status === 429) {
        // Limit one provider-wide cooldown per refresh; repeated throttling pauses all remaining feeds.
        if (rateLimit.retried || attempt === 1 || delay > 90_000) {
          rateLimit.paused = true;
          return { error: reason };
        }
        rateLimit.retried = true;
      } else if (res.status < 500 || delay > 8000) {
        return { error: reason };
      }
    } catch {
      // Secret keys are part of provider URLs. Only fixed reason codes may be published.
    }
    if (attempt === 1) return { error: reason };
    await wait(delay);
  }
}

export async function makeBoard({ apiKey, development = false, asOf = new Date().toISOString(),
  fetchImpl = fetch, wait = sleep } = {}) {
  if (development) apiKey = '123';
  if (!apiKey || !/^[a-zA-Z0-9_-]{3,160}$/.test(apiKey) || (!development && apiKey === '123')) {
    throw new Error('Set AURA_SPORTSDB_KEY to a production key or pass --development for a private test.');
  }
  asOf = utcInstant(asOf);
  if (!asOf) throw new Error('A UTC or offset-qualified observation time is required.');
  const board = { schemaVersion: 1, asOf, source: provider,
    mode: development ? 'development' : 'production', ranking: 'upcoming_start_then_id', limit, categories: [] };
  const rateLimit = { retried: false, paused: false };
  for (const { id, label, leagues } of categories) {
    const feeds = [];
    const candidates = [];
    for (const [leagueId, sourceLabel] of leagues) {
      const response = await requestLeague(leagueId, { apiKey, fetchImpl, wait, rateLimit });
      const result = response.error
        ? { status: 'unavailable', warnings: [response.error], events: [] }
        : parseRows(response.rows, leagueId, asOf, development);
      feeds.push({ leagueId, label: sourceLabel, status: result.status, warnings: result.warnings });
      candidates.push(...result.events);
    }
    let status = 'partial';
    if (feeds.every(feed => feed.status === 'ok')) status = 'ok';
    if (feeds.every(feed => feed.status === 'unavailable')) status = 'unavailable';
    candidates.sort((a, b) => compare(a.startUtc, b.startUtc) || compare(a.id, b.id));
    board.categories.push({ id, label, status, events: candidates.slice(0, limit), feeds });
  }
  if (board.categories.every(category => category.status === 'unavailable')) {
    throw new Error('All schedule feeds unavailable. The previous snapshot was preserved.');
  }
  return board;
}

export async function writeBoard(output, options) {
  const board = await makeBoard(options);
  const target = resolve(output);
  const dir = dirname(target);
  await mkdir(dir, { recursive: true });
  const temp = join(dir, '.' + basename(target) + '.' + randomUUID() + '.tmp');
  try {
    await writeFile(temp, JSON.stringify(board, null, 2) + '\n', { flag: 'wx' });
    await rename(temp, target);
  } finally {
    await rm(temp, { force: true });
  }
  return board;
}

if (process.argv[1] && import.meta.url === pathToFileURL(resolve(process.argv[1])).href) {
  const args = process.argv.slice(2);
  const development = args.includes('--development');
  const paths = args.filter(arg => arg !== '--development');
  if (paths.length !== 1 || paths[0].startsWith('-') || args.length !== paths.length + Number(development)) {
    console.error('Usage: node pilot/aura-sports-board.mjs OUTPUT [--development]');
    process.exitCode = 2;
  } else {
    try {
      const board = await writeBoard(paths[0], { apiKey: process.env.AURA_SPORTSDB_KEY, development });
      console.log(board.asOf, board.mode, board.categories.map(cat =>
        cat.id + '=' + cat.events.length + '(' + cat.status + ')').join(' '));
    } catch (error) {
      console.error(error.message);
      process.exitCode = 1;
    }
  }
}

