import { createServer } from 'node:http';
import { readFile } from 'node:fs/promises';
import { directAssetHeaders, directAssets, directHeaders } from './direct-assets.mjs';
import { createMarketFeedRoutes, enabledMarketSources, marketFeedPaths } from './market-feed-routes.mjs';
import { auraLinkPaths, createAuraLinkRoute } from './aura-link-routes.mjs';

import { serveSportsSchedule, sportsSchedulePath } from './aura-sports-schedule-route.mjs';

const assets = new Map(directAssets.map(([route, path, contentType]) => ['/' + route, { path, contentType }]));
const marketFeed = createMarketFeedRoutes({
  enabledSources: enabledMarketSources(process.env.AURA_ENABLED_VENUES),
  heliusApiKey: process.env.AURA_HELIUS_API_KEY,
  publicWagers: process.env.AURA_PUBLIC_WAGERS,
});

const port = Number(process.env.PORT ?? 3000);
const configuredOrigin = process.env.AURA_LINK_ORIGIN ?? `http://localhost:${port}`;
const linkRoute = createAuraLinkRoute({ ...process.env, AURA_LINK_ORIGIN: configuredOrigin }, { allowDevelopmentOrigins: true });
createServer(async (request, response) => {
  try {
    const url = new URL(request.url, 'http://localhost');
    const path = url.pathname;
    if (path === sportsSchedulePath) {
      const isLocal = ['127.0.0.1', '::1', 'localhost'].includes(process.env.AURA_DIRECT_BIND ?? '127.0.0.1');
      const result = await serveSportsSchedule(new Request(url, { method: request.method }), async () =>
        JSON.parse(await readFile(process.env.AURA_SPORTS_SCHEDULE_FILE ??
          new URL('../build/sports-schedule.json', import.meta.url), 'utf8')), { allowDevelopment: isLocal });
      response.writeHead(result.status, Object.fromEntries(result.headers)).end(await result.text());
      return;
    }
    if (auraLinkPaths.has(path)) {
      const target = new URL(path + url.search, URL.canParse(configuredOrigin) ? configuredOrigin : url);
      if (target.host !== request.headers.host) {
        response.writeHead(403, { ...directHeaders, 'Content-Type': 'text/plain' }).end('LINK origin is unavailable.');
        return;
      }
      const result = await linkRoute(new Request(target, { method: request.method, headers: request.headers }));
      const headers = Object.fromEntries(result.headers);
      const cookies = result.headers.getSetCookie();
      if (cookies.length) headers['set-cookie'] = cookies;
      response.writeHead(result.status, headers).end(await result.text());
      return;
    }
    if (marketFeedPaths.has(path)) {
      const feed = await marketFeed(new Request(url, { method: request.method }),
        async () => JSON.parse(await readFile(new URL('./aura-market-example.json', import.meta.url), 'utf8')));
      response.writeHead(feed.status, Object.fromEntries(feed.headers)).end(await feed.text());
      return;
    }
    if (request.method !== 'GET') {
      response.writeHead(405, { ...directHeaders, Allow: 'GET' }).end();
      return;
    }
    if (path === '/' || path === '/direct' || path === '/direct/publish' || path === '/direct/audit' || path === '/markets' || path === '/oracle' || path === '/sports') {
      response.writeHead(302, { ...directHeaders, Location: path === '/' ? '/markets/' : path + '/' }).end();
      return;
    }
    const asset = assets.get(path.endsWith('/') ? path + 'index.html' : path);
    if (!asset) {
      response.writeHead(404, directHeaders).end('Page not found.');
      return;
    }
    const bytes = await readFile(new URL(asset.path, import.meta.url));
    response.writeHead(200, { ...directHeaders, ...directAssetHeaders[path], 'Content-Type': asset.contentType }).end(bytes);
  } catch {
    response.writeHead(500, directHeaders).end('Unable to load this file.');
  }
}).listen(port, process.env.AURA_DIRECT_BIND ?? '127.0.0.1', () => console.log('Aura static preview listening on port ' + port));
