import { link, lstat, mkdir, mkdtemp, rm, writeFile } from 'node:fs/promises';
import { join } from 'node:path';
import { pathToFileURL } from 'node:url';
import { collectableUpcomingEvents } from '../pilot/aura-upcoming-events.mjs';
import { createUpcomingEvidence, readUpcomingBytes } from '../pilot/aura-upcoming-evidence.mjs';
import { captureF1dbEvidence } from '../pilot/aura-f1db-events.mjs';

const maxBytes = 2 * 1024 * 1024;
const timeoutMs = 15_000;
const userAgent = 'Foundra-Aura-Evidence/1.0 (+https://github.com/Foundra-Labs/Aura)';

function safeId(id) {
  return typeof id === 'string' && id.length > 0 && id.length <= 128 &&
    !/[^a-z0-9-]/u.test(id) && !id.startsWith('-');
}

function utcTime(value) {
  if (typeof value !== 'string' || !value.endsWith('Z') ||
      !/^\d{4}-\d{2}-\d{2}T\d{2}:\d{2}:\d{2}(?:\.\d{3})?Z$/u.test(value)) {
    throw new Error('Expected an ISO UTC timestamp.');
  }
  const time = Date.parse(value);
  const canonical = value.length === 20 ? `${value.slice(0, -1)}.000Z` : value;
  if (!Number.isFinite(time) || new Date(time).toISOString() !== canonical) {
    throw new Error('Invalid ISO UTC timestamp.');
  }
  return time;
}

async function statIfPresent(path) {
  try {
    return await lstat(path);
  } catch (error) {
    if (error.code !== 'ENOENT') throw error;
    return null;
  }
}

async function addEvidence(directory, destination, bundle) {
  await mkdir(directory, { recursive: true });
  if (!(await lstat(directory)).isDirectory()) throw new Error('Archive evidence path is not a directory.');

  // Publish a completed file atomically. A concurrent capture may win the link.
  const scratch = await mkdtemp(join(directory, '.capture-'));
  const temporary = join(scratch, 'record.json');
  try {
    await writeFile(temporary, `${JSON.stringify(bundle, null, 2)}\n`, { flag: 'wx' });
    try {
      await link(temporary, destination);
      return true;
    } catch (error) {
      if (error.code !== 'EEXIST') throw error;
      return false;
    }
  } finally {
    await rm(scratch, { recursive: true, force: true });
  }
}

async function captureSource(url, fetcher, now) {
  let response;
  try {
    response = await fetcher(url, {
      method: 'GET',
      redirect: 'error',
      credentials: 'omit',
      headers: { 'user-agent': userAgent, 'accept-encoding': 'identity' },
      signal: AbortSignal.timeout(timeoutMs),
    });
  } catch {
    return { status: 'failed', phase: 'source request' };
  }
  const exactSource = !response.redirected && (!response.url || response.url === url);
  if (!exactSource || response.status !== 200) {
    await response.body?.cancel().catch(() => {});
    if (exactSource && response.status === 404) return { status: 'pending' };
    return { status: 'failed', phase: 'source request', httpStatus: response.status };
  }
  try {
    return { bytes: await readUpcomingBytes(response, maxBytes), capturedAt: now() };
  } catch {
    await response.body?.cancel().catch(() => {});
    return { status: 'failed', phase: 'read source bytes' };
  }
}

async function captureEvent(event, fetcher, now) {
  if (event.leagueKey !== 'formula-1') return captureSource(event.sourceUrl, fetcher, now);
  const bytes = await captureF1dbEvidence(event, fetcher);
  return bytes === null ? { status: 'pending' } : { bytes, capturedAt: now() };
}

export async function collectUpcomingEvidence(archiveDir, {
  events,
  fetcher = fetch,
  now = () => new Date(),
} = {}) {
  events ??= collectableUpcomingEvents(now().getTime());
  const directory = join(archiveDir, 'evidence');
  const existingDirectory = await statIfPresent(directory);
  if (existingDirectory && !existingDirectory.isDirectory()) {
    throw new Error('Archive evidence path is not a directory.');
  }

  const ids = new Map();
  for (const event of events) {
    if (safeId(event?.id)) ids.set(event.id, (ids.get(event.id) ?? 0) + 1);
  }
  const captures = new Map();
  const outcomes = [];
  for (const event of events) {
    const id = safeId(event?.id) ? event.id : null;
    let phase = 'event configuration';
    try {
      if (id === null || ids.get(id) !== 1) throw new Error('Invalid or duplicate event ID.');
      const start = utcTime(event.resolvesAfter);
      const end = utcTime(event.captureThrough);
      if (end < start) throw new Error('Invalid event window.');
      const url = new URL(event.sourceUrl);
      if (url.protocol !== 'https:' || url.username || url.password || url.hash || url.href !== event.sourceUrl) {
        throw new Error('Expected the exact HTTPS source URL.');
      }
      phase = 'archive lookup';
      const destination = join(directory, `${id}.json`);
      if (await statIfPresent(destination)) {
        outcomes.push({ id, status: 'exists' });
        continue;
      }

      phase = 'capture clock';
      const current = now().getTime();
      if (!Number.isFinite(current)) throw new Error('Invalid capture clock.');
      if (current < start || current > end) {
        outcomes.push({ id, status: current < start ? 'too-early' : 'expired' });
        continue;
      }

      phase = 'source request';
      const cacheKey = event.leagueKey === 'formula-1' ? event.id : event.sourceUrl;
      if (!captures.has(cacheKey)) captures.set(cacheKey, await captureEvent(event, fetcher, now));
      const capture = captures.get(cacheKey);
      if (capture.status) {
        outcomes.push({ id, ...capture });
        continue;
      }

      phase = 'capture clock';
      const { bytes, capturedAt } = capture;
      const finished = capturedAt.getTime();
      if (!Number.isFinite(finished)) throw new Error('Invalid capture clock.');
      if (finished < start || finished > end) {
        outcomes.push({ id, status: 'outside-window' });
        continue;
      }

      phase = 'validate evidence';
      const bundle = await createUpcomingEvidence(event, bytes, capturedAt.toISOString());
      if (bundle === null) {
        outcomes.push({ id, status: 'pending' });
        continue;
      }
      if (!bundle || typeof bundle !== 'object' || Array.isArray(bundle)) {
        throw new Error('Expected a canonical evidence record.');
      }

      phase = 'archive write';
      const added = await addEvidence(directory, destination, bundle);
      outcomes.push({ id, status: added ? 'captured' : 'exists' });
    } catch {
      outcomes.push({ id, status: 'failed', phase });
    }
  }
  return outcomes;
}

async function main([archiveDir, ...extra]) {
  if (!archiveDir || extra.length) throw new Error('Usage: node scripts/collect-upcoming-evidence.mjs ARCHIVE_DIR');
  const outcomes = await collectUpcomingEvidence(archiveDir);
  for (const outcome of outcomes) {
    const log = outcome.status === 'failed' ? console.error : console.log;
    log(JSON.stringify(outcome));
  }
}

if (process.argv[1] && pathToFileURL(process.argv[1]).href === import.meta.url) {
  await main(process.argv.slice(2)).catch(error => {
    console.error(error.message);
    process.exitCode = 1;
  });
}
