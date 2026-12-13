import { createAuraDevnetReader, createMarketFeedRoutes, marketFeedPaths } from './market-feed-routes.mjs';
import { isRetiredAuraLinkPath } from './aura-link-disabled.mjs';
import { serveUpcomingEvidence, serveUpcomingFeed, upcomingEvidencePath, upcomingFeedPath } from './aura-upcoming-evidence-route.mjs';
import { createOfferQuotesRoute, offerQuotesPath } from './aura-offer-quotes.mjs';
import { createOfferVerifier } from './aura-verify-offer.mjs';
import { devnetReporterRosterPath, serveDevnetReporterRoster } from './aura-reporter-roster.mjs';
import { createReferencePriceRoute, referencePricesPath } from './aura-coingecko.mjs';

let gateway;
let quoteGateway;
let referencePrices;

function referencePriceRoute(apiKey) {
  const key = apiKey ?? '';
  if (!referencePrices || referencePrices.apiKey !== key) {
    referencePrices = { apiKey: key, route: createReferencePriceRoute({ apiKey: key }) };
  }
  return referencePrices.route;
}

function response(body, status = 200) {
  return Response.json(body, { status, headers: { 'Cache-Control': 'no-store' } });
}

export default {
  async fetch(request, env) {
    const { pathname: path, search } = new URL(request.url);
    if (path === referencePricesPath) return referencePriceRoute(env.COINGECKO_API_KEY)(request);
    if (path === devnetReporterRosterPath) return serveDevnetReporterRoster(request, env.AURA_DEVNET_REPORTER_ROSTER);
    if (path === offerQuotesPath) {
      const db = env.AURA_OFFER_QUOTES;
      const heliusApiKey = env.AURA_HELIUS_API_KEY;
      if (!quoteGateway || quoteGateway.db !== db || quoteGateway.heliusApiKey !== heliusApiKey) {
        const readDevnet = createAuraDevnetReader({ heliusApiKey });
        const verifyOffer = createOfferVerifier({ request: (method, params) => readDevnet(rpc => rpc(method, params)) });
        quoteGateway = { db, heliusApiKey, route: createOfferQuotesRoute({ db, verifyOffer }) };
      }
      return quoteGateway.route(request);
    }
    if (path === upcomingEvidencePath) return serveUpcomingEvidence(request);
    if (path === upcomingFeedPath) return serveUpcomingFeed(request);
    if (isRetiredAuraLinkPath(path)) return response({ error: 'Not found.' }, 404);
    if (marketFeedPaths.has(path)) {
      if (path === '/api/aura-feed' && search && env.MARKET_EVIDENCE_LIMIT) {
        const key = request.headers.get('CF-Connecting-IP') || 'unknown';
        if (!(await env.MARKET_EVIDENCE_LIMIT.limit({ key })).success) {
          return Response.json({ error: 'Verification limit reached. Try again in a minute.' }, { status: 429,
            headers: { 'Cache-Control': 'no-store', 'Access-Control-Allow-Origin': '*' } });
        }
      }
      const publicWagers = env.AURA_PUBLIC_WAGERS ?? '';
      const heliusApiKey = env.AURA_HELIUS_API_KEY;
      if (gateway?.publicWagers !== publicWagers || gateway.heliusApiKey !== heliusApiKey) {
        gateway = { publicWagers, heliusApiKey, route: createMarketFeedRoutes({ heliusApiKey, publicWagers }) };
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
