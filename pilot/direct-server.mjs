import { createServer } from 'node:http';
import { readFile } from 'node:fs/promises';
import { DatabaseSync } from 'node:sqlite';
import { Readable } from 'node:stream';
import { readMarketExampleFixture } from '../aura-market-example-fixture.mjs';
import { verifyMarketExample } from '../verify-aura-market-example.mjs';
import { directAssetHeaders, directAssets, directHeaders } from './direct-assets.mjs';
import { buildNoaaReceiptAssets } from './build-noaa-receipt-assets.mjs';
import { auraFeed, createAuraDevnetReader, createMarketFeedRoutes, marketFeedPaths } from './market-feed-routes.mjs';
import { settlementRecord, withPublishedProof } from './aura-published-feed.mjs';
import { isRetiredAuraLinkPath } from './aura-link-disabled.mjs';
import { serveUpcomingEvidence, serveUpcomingFeed, upcomingEvidencePath, upcomingFeedPath } from './aura-upcoming-evidence-route.mjs';
import { createOfferQuotesRoute, offerQuotesPath } from './aura-offer-quotes.mjs';
import { createOfferVerifier } from './aura-verify-offer.mjs';
import { devnetReporterRosterPath, serveDevnetReporterRoster } from './aura-reporter-roster.mjs';
import { createReferencePriceRoute, referencePricesPath } from './aura-coingecko.mjs';

const assets = new Map(directAssets.map(([route, path, contentType]) => ['/' + route, { path, contentType }]));
for (const [path, contentType, bytes] of await buildNoaaReceiptAssets()) {
  assets.set(path, { contentType, bytes });
}
const marketFeed = createMarketFeedRoutes({
  heliusApiKey: process.env.AURA_HELIUS_API_KEY,
  publicWagers: process.env.AURA_PUBLIC_WAGERS,
});
const loadExample = async () => JSON.parse(await readFile(new URL('./aura-market-example.json', import.meta.url), 'utf8'));
let archive;
function loadArchive() {
  return archive ??= (async () => {
    const fixture = await readMarketExampleFixture();
    const { record, example } = await verifyMarketExample(fixture);
    fixture.verifyConsumed();
    const settlement = settlementRecord(record, fixture.finalizedAccountSlot(record.market));
    return { ...auraFeed, status: 'archived', observedAt: fixture.observedAt,
      markets: [withPublishedProof(settlement, example.terms)] };
  })();
}

const localQuotes = new DatabaseSync(':memory:');
localQuotes.exec(await readFile(new URL('./aura-offer-quotes.sql', import.meta.url), 'utf8'));
const changeCount = localQuotes.prepare('SELECT changes() AS count');
const quoteDatabase = {
  prepare(sql) {
    return {
      bind(...params) {
        const statement = localQuotes.prepare(sql);
        return {
          all: () => ({ success: true, results: statement.all(...params), meta: { changes: changeCount.get().count } }),
        };
      },
    };
  },
  batch(statements) {
    localQuotes.exec('BEGIN');
    try {
      const results = statements.map(statement => statement.all());
      localQuotes.exec('COMMIT');
      return results;
    } catch (error) {
      localQuotes.exec('ROLLBACK');
      throw error;
    }
  },
};
const readDevnet = createAuraDevnetReader({ heliusApiKey: process.env.AURA_HELIUS_API_KEY });
const referencePrices = createReferencePriceRoute({ apiKey: process.env.COINGECKO_API_KEY });
const offerQuotes = createOfferQuotesRoute({ db: quoteDatabase,
  verifyOffer: createOfferVerifier({ request: (method, params) => readDevnet(rpc => rpc(method, params)) }) });

const port = Number(process.env.PORT ?? 3000);
createServer(async (request, response) => {
  try {
    const url = new URL(request.url, 'http://localhost');
    const path = url.pathname;
    if (path === referencePricesPath) {
      const result = await referencePrices(new Request(url, { method: request.method }));
      response.writeHead(result.status, Object.fromEntries(result.headers)).end(await result.text());
      return;
    }
    if (path === devnetReporterRosterPath) {
      const result = serveDevnetReporterRoster(new Request(url, { method: request.method }), process.env.AURA_DEVNET_REPORTER_ROSTER);
      response.writeHead(result.status, Object.fromEntries(result.headers)).end(await result.text());
      return;
    }
    if (path === offerQuotesPath) {
      const target = new URL(path + url.search, 'http://' + request.headers.host);
      const body = request.method === 'POST' ? { body: Readable.toWeb(request), duplex: 'half' } : {};
      const result = await offerQuotes(new Request(target, { method: request.method, headers: request.headers, ...body }));
      response.writeHead(result.status, Object.fromEntries(result.headers)).end(await result.text());
      return;
    }
    if (path === upcomingEvidencePath || path === upcomingFeedPath) {
      const handler = path === upcomingEvidencePath ? serveUpcomingEvidence : serveUpcomingFeed;
      const result = await handler(new Request(url, { method: request.method }));
      response.writeHead(result.status, Object.fromEntries(result.headers)).end(Buffer.from(await result.arrayBuffer()));
      return;
    }
    if (isRetiredAuraLinkPath(path)) {
      response.writeHead(404, directHeaders).end('Page not found.');
      return;
    }
    if (marketFeedPaths.has(path)) {
      const feed = await marketFeed(new Request(url, { method: request.method }), loadExample, loadArchive);
      response.writeHead(feed.status, Object.fromEntries(feed.headers)).end(await feed.text());
      return;
    }
    if (request.method !== 'GET') {
      response.writeHead(405, { ...directHeaders, Allow: 'GET' }).end();
      return;
    }
    if (path === '/' || path === '/direct' || path === '/direct/publish' || path === '/direct/audit' || path === '/markets' || path === '/oracle' || path === '/receipts') {
      response.writeHead(302, { ...directHeaders, Location: path === '/' ? '/markets/' : path + '/' }).end();
      return;
    }
    const asset = assets.get(path.endsWith('/') ? path + 'index.html' : path);
    if (!asset) {
      response.writeHead(404, directHeaders).end('Page not found.');
      return;
    }
    const bytes = asset.bytes ?? await readFile(new URL(asset.path, import.meta.url));
    response.writeHead(200, { ...directHeaders, ...directAssetHeaders[path], 'Content-Type': asset.contentType }).end(bytes);
  } catch {
    response.writeHead(500, directHeaders).end('Unable to load this file.');
  }
}).listen(port, process.env.AURA_DIRECT_BIND ?? '127.0.0.1', () => console.log('Aura static preview listening on port ' + port));
