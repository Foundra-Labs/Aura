import { readUpcomingArchive, readUpcomingBytes, replayUpcomingEvidence,
  upcomingArchiveLimit, upcomingTerms, upcomingTermsSha256 } from './aura-upcoming-evidence.mjs';
import { findUpcomingEvent, upcomingPickEvents } from './aura-upcoming-events.mjs';

export const upcomingEvidencePath = '/api/aura-upcoming-evidence';
export const upcomingFeedPath = '/api/aura-upcoming';
const archiveBase = 'https://raw.githubusercontent.com/Foundra-Labs/Aura/aura-event-evidence/evidence/';

function statusResponse(status, http, cacheSeconds = 0) {
  return Response.json({ status }, { status: http, headers: {
    'Cache-Control': cacheSeconds ? `public, max-age=${cacheSeconds}` : 'no-store',
  } });
}

export async function serveUpcomingFeed(request, now = Date.now()) {
  if (request.method !== 'GET') {
    return new Response(null, { status: 405, headers: { Allow: 'GET', 'Cache-Control': 'no-store' } });
  }
  if (new URL(request.url).search) return statusResponse('unexpected_query', 400);
  const events = await Promise.all(upcomingPickEvents(now).map(async event => ({
    terms: upcomingTerms(event),
    termsSha256: await upcomingTermsSha256(event),
    status: now < Date.parse(event.closesAt) ? 'open' : 'closed',
    evidencePath: upcomingEvidencePath + '?' + new URLSearchParams({ id: event.id }),
  })));
  return Response.json({ format: 'foundra-aura/upcoming-feed/v1', generatedAt: new Date(now).toISOString(), events }, {
    headers: { 'Cache-Control': 'public, max-age=60' },
  });
}

export async function serveUpcomingEvidence(request, { requestArchive = fetch, now = Date.now() } = {}) {
  if (request.method !== 'GET') {
    return new Response(null, { status: 405, headers: { Allow: 'GET', 'Cache-Control': 'no-store' } });
  }
  const parameters = new URL(request.url).searchParams;
  const event = parameters.size === 1 && findUpcomingEvent(parameters.get('id'));
  if (!event) return statusResponse('unknown_event', 404);
  if (now < Date.parse(event.resolvesAfter)) return statusResponse('pending', 404, 60);

  try {
    const url = archiveBase + event.id + '.json';
    const response = await requestArchive(url, {
      redirect: 'error', credentials: 'omit', signal: AbortSignal.timeout(6000),
      cf: { cacheEverything: true, cacheTtlByStatus: { '200-299': 3600, '404': 120, '500-599': 0 } },
    });
    if (response.redirected || (response.url && response.url !== url)) {
      await response.body?.cancel().catch(() => {});
      return statusResponse('archive_unavailable', 503, 60);
    }
    if (response.status === 404) {
      await response.body?.cancel().catch(() => {});
      return statusResponse(now > Date.parse(event.captureThrough) ? 'unresolved' : 'awaiting_capture', 404, 120);
    }
    if (response.status !== 200) {
      await response.body?.cancel().catch(() => {});
      return statusResponse('archive_unavailable', 503, 60);
    }
    const bytes = await readUpcomingBytes(response, upcomingArchiveLimit);
    const archive = readUpcomingArchive(bytes);
    const result = await replayUpcomingEvidence(event, archive);
    if (Date.parse(result.capturedAt) > now) return statusResponse('archive_unavailable', 503, 60);
    return new Response(bytes, { headers: {
      'Content-Type': 'application/json',
      'Cache-Control': 'public, max-age=3600, no-transform',
      'Content-Disposition': `attachment; filename="${event.id}.json"`,
      'X-Content-Type-Options': 'nosniff',
    } });
  } catch {
    return statusResponse('archive_unavailable', 503, 60);
  }
}
