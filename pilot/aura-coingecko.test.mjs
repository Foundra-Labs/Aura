import assert from 'node:assert/strict';
import { readFileSync } from 'node:fs';
import {
  coinGeckoDemoKey, createReferencePriceRoute, parseCoinGeckoMarkets, referencePricesFormat, referencePricesPath,
} from './aura-coingecko.mjs';
import { pagesWorkerRoutes } from './aura-market-pages.mjs';

const markets = [
  {
    id: 'bitcoin', symbol: 'btc', name: 'Bitcoin', current_price: 97250.12,
    market_cap: 1_920_000_000_000, market_cap_rank: 1, total_volume: 38_400_000_000,
    price_change_percentage_24h: 1.25, last_updated: '2026-12-13T05:00:00.000Z',
  },
  {
    id: 'ethereum', symbol: 'eth', name: 'Ethereum', current_price: 3520.5,
    market_cap: 424_000_000_000, market_cap_rank: 2, total_volume: 18_200_000_000,
    price_change_percentage_24h: -0.4, last_updated: '2026-12-13T05:00:00.000Z',
  },
  {
    id: 'solana', symbol: 'sol', name: 'Solana', current_price: 188.42,
    market_cap: 91_000_000_000, market_cap_rank: 6, total_volume: 4_100_000_000,
    price_change_percentage_24h: 3.08, last_updated: '2026-12-13T05:00:00.000Z',
  },
];

assert.deepEqual(parseCoinGeckoMarkets(markets).map(asset => asset.symbol), ['SOL', 'BTC', 'ETH']);
assert.equal(parseCoinGeckoMarkets(markets)[0].priceUsd, 188.42);
assert.equal(parseCoinGeckoMarkets([{ ...markets[2], current_price: '188.42' }]).length, 0);
assert.equal(parseCoinGeckoMarkets([{ ...markets[2], name: 'Not Solana' }]).length, 0);
assert.equal(parseCoinGeckoMarkets([{ ...markets[2], price_change_percentage_24h: null }])[0].change24hPercent, null);
assert.equal(parseCoinGeckoMarkets([{ id: 'dogecoin', symbol: 'doge', name: 'Dogecoin', current_price: 0.1 }]).length, 0);
assert.equal(coinGeckoDemoKey(''), '');
assert.equal(coinGeckoDemoKey('short'), '');
assert.equal(coinGeckoDemoKey('CG-demo_key-1'), 'CG-demo_key-1');
assert.equal(coinGeckoDemoKey('bad key'), '');

const copyFiles = ['../README.md', 'aura-markets.html', 'aura-methodology.html', 'aura-noaa-receipt.html', 'direct.html', 'aura-agent-guide.json'];
for (const file of copyFiles) {
  const text = readFileSync(new URL(file, import.meta.url), 'utf8');
  assert.doesNotMatch(text, /\bfree\b/i, `${file} still contains the word free`);
}
const readme = readFileSync(new URL('../README.md', import.meta.url), 'utf8');
assert.match(readme, /^## How CoinGecko API is used$/m);
assert.match(readme, /^## How Solana is used$/m);
const marketsPage = readFileSync(new URL('aura-markets.html', import.meta.url), 'utf8');
assert.match(marketsPage, /Data provided by <a href="https:\/\/www\.coingecko\.com\/"/);
assert.match(marketsPage, /src="\/markets\/reference-prices\.js"/);
assert.equal(pagesWorkerRoutes().include.includes(referencePricesPath), true);
const marketsQuery = 'vs_currency=usd&ids=solana%2Cbitcoin%2Cethereum&order=market_cap_desc&per_page=3&page=1&sparkline=false&price_change_percentage=24h';
const proMarketsUrl = `https://pro-api.coingecko.com/api/v3/coins/markets?${marketsQuery}`;
const demoMarketsUrl = `https://api.coingecko.com/api/v3/coins/markets?${marketsQuery}`;

let clock = Date.parse('2026-12-13T05:00:00.000Z');
let calls = 0;
let mode = 'ok';
const seen = [];
const route = createReferencePriceRoute({
  now: () => clock,
  apiKey: 'CG-demo_key-1',
  fetchImpl: async (url, init) => {
    calls += 1;
    seen.push({
      url: String(url),
      proKey: init.headers['x-cg-pro-api-key'],
      demoKey: init.headers['x-cg-demo-api-key'],
      accept: init.headers.Accept,
      userAgent: init.headers['User-Agent'],
    });
    assert.equal(init.method, 'GET');
    assert.equal(init.redirect, 'manual');
    assert.equal(init.headers['User-Agent'], 'foundra-aura/1.0');
    assert.equal(String(url).includes('CG-demo_key-1'), false);
    if (mode === 'limit') return new Response('{"error":"slow down"}', { status: 429, headers: { 'Content-Type': 'application/json' } });
    if (mode === 'down') return new Response('nope', { status: 503 });
    if (mode === 'junk') return Response.json([{ id: 'solana', symbol: 'sol', name: 'Solana', current_price: null }]);
    return Response.json(markets);
  },
});

const request = (query = '') => new Request('https://markets.foundraaura.com' + referencePricesPath + query);
const fresh = await (await route(request())).json();
assert.equal(calls, 1);
assert.equal(fresh.format, referencePricesFormat);
assert.equal(fresh.status, 'fresh');
assert.equal(fresh.attribution.text, 'Data provided by CoinGecko');
assert.equal(fresh.attribution.url, 'https://www.coingecko.com/');
assert.deepEqual(fresh.assets.map(asset => [asset.symbol, asset.priceUsd, asset.change24hPercent, asset.marketCapRank]), [
  ['SOL', 188.42, 3.08, 6],
  ['BTC', 97250.12, 1.25, 1],
  ['ETH', 3520.5, -0.4, 2],
]);
assert.equal(JSON.stringify(fresh).includes('CG-demo_key-1'), false);
assert.equal(seen[0].proKey, 'CG-demo_key-1');
assert.equal(seen[0].demoKey, undefined);
assert.equal(seen[0].userAgent, 'foundra-aura/1.0');
assert.equal(seen[0].url, proMarketsUrl);
clock += 30_000;
assert.equal((await (await route(request())).json()).status, 'fresh');
assert.equal(calls, 1);
assert.equal((await route(new Request(request().url, { method: 'POST' }))).status, 405);
assert.equal((await route(request('?ids=solana'))).status, 400);

clock += 31_000;
mode = 'limit';
const stale = await (await route(request())).json();
assert.equal(stale.status, 'stale');
assert.equal(stale.reason, 'rate_limited');
assert.equal(stale.assets[0].priceUsd, 188.42);
assert.equal(stale.attribution.name, 'CoinGecko');
assert.equal(calls, 2);
clock += 10_000;
assert.equal((await (await route(request())).json()).status, 'stale');
assert.equal(calls, 2);

clock += 15 * 60_000;
const paused = await route(request());
const pausedBody = await paused.json();
assert.equal(paused.status, 503);
assert.equal(pausedBody.status, 'unavailable');
assert.equal(pausedBody.reason, 'rate_limited');
assert.deepEqual(pausedBody.assets, []);
assert.equal(pausedBody.attribution.text, 'Data provided by CoinGecko');
assert.equal(JSON.stringify(pausedBody).includes('188.42'), false);

mode = 'ok';
clock += 31_000;
const again = await (await route(request())).json();
assert.equal(again.status, 'fresh');
assert.equal(again.assets.length, 3);

const publicRoute = createReferencePriceRoute({
  now: () => clock,
  fetchImpl: async (url, init) => {
    assert.equal(String(url), demoMarketsUrl);
    assert.equal(init.redirect, 'manual');
    assert.equal(init.headers['User-Agent'], 'foundra-aura/1.0');
    assert.equal(init.headers['x-cg-demo-api-key'], undefined);
    assert.equal(init.headers['x-cg-pro-api-key'], undefined);
    return Response.json(markets);
  },
});
const open = await (await publicRoute(request())).json();
assert.equal(open.status, 'fresh');
assert.equal(open.assets[0].symbol, 'SOL');

for (const status of [400, 401]) {
  const attempts = [];
  const fallback = createReferencePriceRoute({
    now: () => clock,
    apiKey: 'CG-demo_key-1',
    fetchImpl: async (url, init) => {
      attempts.push(String(url));
      assert.equal(init.redirect, 'manual');
      assert.equal(init.headers['User-Agent'], 'foundra-aura/1.0');
      if (String(url) === proMarketsUrl) {
        assert.equal(init.headers['x-cg-pro-api-key'], 'CG-demo_key-1');
        return new Response('{"error":"plan"}', { status });
      }
      assert.equal(String(url), demoMarketsUrl);
      assert.equal(init.headers['x-cg-demo-api-key'], 'CG-demo_key-1');
      assert.equal(init.headers['x-cg-pro-api-key'], undefined);
      return Response.json(markets);
    },
  });
  const recovered = await (await fallback(request())).json();
  assert.equal(recovered.status, 'fresh');
  assert.equal(recovered.assets[0].symbol, 'SOL');
  assert.deepEqual(attempts, [proMarketsUrl, demoMarketsUrl]);
}

mode = 'junk';
clock += 61_000;
const held = await (await route(request())).json();
assert.equal(held.status, 'stale');
assert.equal(held.reason, 'unavailable');
assert.equal(held.assets[0].priceUsd, 188.42);
clock += 15 * 60_000;
const empty = await route(request());
assert.equal(empty.status, 503);
assert.deepEqual((await empty.json()).assets, []);
