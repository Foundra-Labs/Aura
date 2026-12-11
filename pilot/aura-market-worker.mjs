import { createMarketFeedRoutes, enabledMarketSources, marketFeedPaths } from './market-feed-routes.mjs';
import { isRetiredAuraLinkPath } from './aura-link-disabled.mjs';
import { serveUpcomingEvidence, serveUpcomingFeed, upcomingEvidencePath, upcomingFeedPath } from './aura-upcoming-evidence-route.mjs';

import { serveSportsSchedule, sportsSchedulePath } from './aura-sports-schedule-route.mjs';

let gateway;

function response(body, status = 200) {
  return Response.json(body, { status, headers: { 'Cache-Control': 'no-store' } });
}

async function readXPost(request, env) {
  const url = new URL(request.url);
  if (request.method !== 'GET') return response({ error: 'Use GET.' }, 405);
  const id = url.searchParams.get('id');
  if (!/^\d{5,22}$/.test(id ?? '')) return response({ error: 'Use a public X post ID.' }, 400);
  if (!env.X_BEARER_TOKEN || !env.X_LOOKUP_LIMIT) return response({ error: 'Paste the post text to continue.' }, 503);
  const ip = request.headers.get('CF-Connecting-IP') || 'unknown';
  const { success } = await env.X_LOOKUP_LIMIT.limit({ key: ip });
  if (!success) return response({ error: 'X lookup limit reached. Paste the post text to continue.' }, 429);

  const cacheKey = new Request(`${url.origin}/api/x-post?id=${id}`);
  const cached = await caches.default.match(cacheKey);
  if (cached) return cached;
  try {
    const result = await fetch(`https://api.x.com/2/tweets/${id}?tweet.fields=note_tweet`, {
      headers: { authorization: `Bearer ${env.X_BEARER_TOKEN}` },
      redirect: 'manual', signal: AbortSignal.timeout(5000),
    });
    if (!result.ok) return response({ error: 'X lookup failed. Paste the post text to continue.' }, 502);
    const { data } = await result.json();
    const text = data?.note_tweet?.text ?? data?.text;
    if (data?.id !== id || typeof text !== 'string' || text.length > 30000) {
      return response({ error: 'X returned no public post text.' }, 502);
    }
    const publicPost = Response.json({ id, text }, { headers: { 'Cache-Control': 'public, max-age=300' } });
    await caches.default.put(cacheKey, publicPost.clone());
    return publicPost;
  } catch {
    return response({ error: 'X lookup failed. Paste the post text to continue.' }, 502);
  }
}

export default {
  async fetch(request, env) {
    const { pathname: path, search } = new URL(request.url);
    if (path === upcomingEvidencePath) return serveUpcomingEvidence(request);
    if (path === upcomingFeedPath) return serveUpcomingFeed(request);
    if (path === sportsSchedulePath) {
      return serveSportsSchedule(request, () => env.AURA_SPORTS_SCHEDULE?.get('sports-schedule-v1', 'json'));
    }
    if (isRetiredAuraLinkPath(path)) return response({ error: 'Not found.' }, 404);
    if (path === '/api/x-post') return readXPost(request, env);
    if (marketFeedPaths.has(path)) {
      if ((path === '/api/market-evidence' || search) && env.MARKET_EVIDENCE_LIMIT) {
        const key = request.headers.get('CF-Connecting-IP') || 'unknown';
        if (!(await env.MARKET_EVIDENCE_LIMIT.limit({ key })).success) {
          return Response.json({ error: 'Verification limit reached. Try again in a minute.' }, { status: 429,
            headers: { 'Cache-Control': 'no-store', 'Access-Control-Allow-Origin': '*' } });
        }
      }
      const enabledSources = enabledMarketSources(env.AURA_ENABLED_VENUES);
      const publicWagers = env.AURA_PUBLIC_WAGERS ?? '';
      const key = JSON.stringify([enabledSources, publicWagers]);
      const heliusApiKey = env.AURA_HELIUS_API_KEY;
      if (gateway?.key !== key || gateway.heliusApiKey !== heliusApiKey) {
        gateway = { key, heliusApiKey, route: createMarketFeedRoutes({ enabledSources, heliusApiKey, publicWagers }) };
      }
      return gateway.route(request, async () => {
        const file = await env.ASSETS.fetch(new Request(new URL('/markets/example.json', request.url)));
        if (!file.ok) throw new Error('The Aura proof package is unavailable.');
        return file.json();
      }, async () => {
        try {
          const file = await env.ASSETS.fetch(new Request(new URL('/markets/verified-settlement.json', request.url)));
          return file.ok ? await file.json() : null;
        } catch { return null; }
      });
    }
    return env.ASSETS.fetch(request);
  },
};
