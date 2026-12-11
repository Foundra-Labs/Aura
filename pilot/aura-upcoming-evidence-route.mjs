import { upcomingEvidenceLimit, readUpcomingBytes } from './aura-upcoming-evidence.mjs';
import { upcomingEvents } from './aura-upcoming-events.mjs';

export const upcomingEvidencePath = '/api/aura-upcoming-evidence';
const archiveBase = 'https://raw.githubusercontent.com/Foundra-Labs/Aura/aura-event-evidence/evidence/';
const archiveLimit = 4 * Math.ceil(upcomingEvidenceLimit / 3) + 32_768;

function statusResponse(status, http, cacheSeconds = 0) {
  return Response.json({ status }, { status: http, headers: {
    'Cache-Control': cacheSeconds ? `public, max-age=${cacheSeconds}` : 'no-store',
  } });
}

export async function serveUpcomingEvidence(request, { requestArchive = fetch, now = Date.now() } = {}) {
  if (request.method !== 'GET') {
    return new Response(null, { status: 405, headers: { Allow: 'GET', 'Cache-Control': 'no-store' } });
  }
  const parameters = new URL(request.url).searchParams;
  const event = parameters.size === 1 && upcomingEvents.find(item => item.id === parameters.get('id'));
  if (!event) return statusResponse('unknown_event', 404);
  if (now < Date.parse(event.resolvesAfter)) return statusResponse('pending', 404, 60);

  try {
    const response = await requestArchive(archiveBase + event.id + '.json', {
      redirect: 'error', signal: AbortSignal.timeout(6000),
      cf: { cacheEverything: true, cacheTtlByStatus: { '200-299': 3600, '404': 120, '500-599': 0 } },
    });
    if (response.status === 404) {
      return statusResponse(now > Date.parse(event.captureThrough) ? 'unresolved' : 'awaiting_capture', 404, 120);
    }
    if (!response.ok) return statusResponse('archive_unavailable', 503, 60);
    const bytes = await readUpcomingBytes(response, archiveLimit);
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
