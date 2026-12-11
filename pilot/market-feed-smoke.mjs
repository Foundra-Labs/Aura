import assert from 'node:assert/strict';
import { readFileSync } from 'node:fs';
import { createMarketFeedRoutes, marketFeedPaths } from './market-feed-routes.mjs';
import { upcomingEvidencePath, upcomingFeedPath } from './aura-upcoming-evidence-route.mjs';
import { marketTerms, templates } from './aura-market-catalog.js';
import { liveChallengeFeed, liveChallenges } from './aura-live-challenges.js';
import { americanOdds, readWagerPricing, splitMoneyline, wagerPricing } from './aura-moneyline.js';
import { PROOF_MARKET_BINARY_SHA256, PROOF_MARKET_PROGRAM } from './aura-market-deployment.js';

const guide = JSON.parse(readFileSync(new URL('./aura-agent-guide.json', import.meta.url), 'utf8'));
const example = JSON.parse(readFileSync(new URL('./aura-market-example.json', import.meta.url), 'utf8'));
assert.equal(guide.program.address, PROOF_MARKET_PROGRAM);
assert.equal(guide.program.binarySha256, PROOF_MARKET_BINARY_SHA256);
assert.equal(guide.example.market, example.market);
assert.deepEqual(new Set(guide.readEndpoints.map(endpoint => endpoint.path)),
  new Set([...marketFeedPaths].filter(path => path.startsWith('/api/aura-')).concat(upcomingEvidencePath, upcomingFeedPath)));

const boardRequest = new Request('https://example.test/api/aura-wagers');
const emptyBoard = createMarketFeedRoutes({ fetchImpl: () => assert.fail('An empty board must not query RPC.') });
assert.deepEqual(await (await emptyBoard(boardRequest)).json().then(result => result.wagers), []);
assert.equal((await emptyBoard(new Request(boardRequest.url + '?market=' + example.market))).status, 400);

const fixture = JSON.parse(readFileSync(new URL('../fixtures/aura-market-example-devnet.json', import.meta.url), 'utf8'));
const accounts = new Map(fixture.records.filter(({ method }) => method === 'getAccountInfo')
  .map(({ params, result }) => [params[0], result.value]));
const settledAccount = accounts.get(example.market);
const bytes = Buffer.from(settledAccount.data[0], 'base64');
bytes.writeBigUInt64LE(1n, 0);
bytes.writeBigUInt64LE(0n, 48);
bytes.fill(0, 288);
const fundedAccount = { ...settledAccount, data: [bytes.toString('base64'), 'base64'] };
const missingAccount = '11111111111111111111111111111111';
let boardTime = Date.parse('2026-12-08T08:00:00Z');
let boardAccount = fundedAccount;
let boardAvailable = true;
const allowlistedBoard = createMarketFeedRoutes({ publicWagers: `bad,${example.market},${missingAccount},${example.market}`,
  now: () => boardTime, fetchImpl: async (_, { body }) => {
    const { id, method, params } = JSON.parse(body);
    if (!boardAvailable) return new Response(null, { status: 503 });
    if (method === 'getMultipleAccounts') {
      assert.deepEqual(params, [[example.market, missingAccount], { commitment: 'finalized', encoding: 'base64' }]);
      return Response.json({ id, result: { context: { slot: Number(example.finalSlot) + 1 }, value: [boardAccount, null] } });
    }
    return Response.json({ id, result: method === 'getGenesisHash' ? 'EtWTRABZaYq6iMfeYKouRu166VU2xqa1wcaWoxPkrZBG' :
      { value: accounts.get(params[0]) } });
  },
});
const fundedBoard = await (await allowlistedBoard(boardRequest)).json();
assert.equal(fundedBoard.status, 'fresh');
assert.equal(fundedBoard.wagers.length, 1);
assert.equal(fundedBoard.wagers[0].market, example.market);
assert.equal(fundedBoard.wagers[0].state, 'funded');
assert.deepEqual(fundedBoard.wagers[0].stakeLamports, { yes: '120000', no: '280000' });
assert.deepEqual(Object.keys(fundedBoard.wagers[0]).sort(), [
  'cutoffSlot', 'market', 'observedSlot', 'reportBySlot', 'stakeLamports', 'state', 'verification',
]);
boardTime += 30_000;
boardAccount = settledAccount;
const settledBoard = await (await allowlistedBoard(boardRequest)).json();
assert.equal(settledBoard.wagers[0].state, 'paid-yes');
assert.deepEqual(settledBoard.wagers[0].payoutLamports, { yes: '400000', no: '0' });
boardTime += 30_000;
boardAvailable = false;
assert.equal(await (await allowlistedBoard(boardRequest)).json().then(result => result.status), 'stale');
boardTime += 300_000;
assert.equal((await allowlistedBoard(boardRequest)).status, 503);

const request = path => new Request('https://example.test' + path);
const retired = createMarketFeedRoutes({ enabledSources: ['legacy-source'],
  fetchImpl: () => assert.fail('Retired endpoints must not contact any source.') });
for (const path of ['/api/market-feeds', '/api/market-feeds?source=legacy-source&id=101',
  '/api/market-evidence?source=legacy-source&id=101&rulesSha256=' + '01'.repeat(32),
  '/api/x-post?id=12345', '/api/sports-schedule']) {
  const response = await retired(request(path));
  assert.equal(response.status, 410);
  assert.deepEqual(await response.json(), { error: 'This endpoint has been retired.', code: 'retired' });
}
assert.equal((await retired(request('/api/aura-feed'), () => { throw new Error('Unavailable archive'); })).status, 503);

const observedAt = '2026-12-07T12:00:00.000Z';
const pin = { version: 1, source: 'legacy-source', id: 'CATALOG-101', rulesSha256: '01'.repeat(32),
  schedule: { closesAt: '2027-01-31T15:00:00.000Z' } };
const line = { kind: 'last-trade', yesBps: 3500, observedAt };
assert.deepEqual(splitMoneyline(2_000_000n, line.yesBps), { yes: 700_000n, no: 1_300_000n });
assert.deepEqual(splitMoneyline(3n, 5000), { yes: 2n, no: 1n });
assert.equal(splitMoneyline(2n, 9999), null);
assert.equal(splitMoneyline(1n << 64n, 5000), null);
assert.equal(americanOdds(700_000n, 1_300_000n), '+186');
assert.equal(americanOdds(1_300_000n, 700_000n), '-186');
const pricing = wagerPricing(pin, line, 700_000n, 1_300_000n);
assert.equal(pricing.mode, 'published');
const signedTerms = marketTerms(templates.at(-1), 'Archived question?', 'Saved original source', undefined, pin, pricing);
assert.deepEqual(JSON.parse(signedTerms).marketSource, pin);
assert.deepEqual(readWagerPricing(signedTerms, 700_000n, 1_300_000n), pricing);
assert.throws(() => readWagerPricing(signedTerms, 700_001n, 1_299_999n), /does not match/);
assert.equal(wagerPricing(pin, line, 700_001n, 1_299_999n).mode, 'override');
assert.deepEqual(wagerPricing(undefined, undefined, 1n, 3n), { version: 1, mode: 'custom' });

let challengeNow = 1_800_000_000_000;
let challengeSlot = 10_000;
const challengeRpc = [];
const challenges = createMarketFeedRoutes({ now: () => challengeNow, fetchImpl: async (url, options) => {
  const { id, method, params } = JSON.parse(options.body);
  const host = new URL(url).hostname;
  challengeRpc.push([host, method]);
  assert.match(host, /^(api\.devnet|explorer-api\.devnet)\.solana\.com$/);
  if (challengeSlot === null) return new Response(null, { status: 503 });
  if (method === 'getGenesisHash') {
    return Response.json({ id, result: host.startsWith('api.') ? 'another-network' : 'EtWTRABZaYq6iMfeYKouRu166VU2xqa1wcaWoxPkrZBG' });
  }
  assert.equal(host, 'explorer-api.devnet.solana.com');
  assert.equal(method, 'getSlot');
  assert.deepEqual(params, [{ commitment: 'finalized' }]);
  return Response.json({ id, result: challengeSlot });
} });
const readChallenges = () => challenges(request('/api/aura-challenges'));
assert.equal((await challenges(request('/api/aura-challenges?slot=1'))).status, 400);
assert.equal(challengeRpc.length, 0);
const [challengeFirst, challengeSecond] = await Promise.all([readChallenges(), readChallenges()]);
const listing = await challengeFirst.json();
assert.deepEqual(listing, await challengeSecond.json());
assert.deepEqual(listing, { format: liveChallengeFeed, network: 'solana:devnet', status: 'fresh',
  observedAt: new Date(challengeNow).toISOString(), finalizedSlot: challengeSlot, challenges: liveChallenges(challengeSlot) });
assert.deepEqual(challengeRpc, [['api.devnet.solana.com', 'getGenesisHash'],
  ['explorer-api.devnet.solana.com', 'getGenesisHash'], ['explorer-api.devnet.solana.com', 'getSlot']]);
challengeSlot = null;
challengeNow += 30_000;
assert.deepEqual(await (await readChallenges()).json(), { ...listing, status: 'stale' });
challengeNow += 271_000;
const unavailableChallenges = await readChallenges();
assert.equal(unavailableChallenges.status, 503);
assert.deepEqual((await unavailableChallenges.json()).challenges, []);
const rpcCalls = [];
let primaryAvailable = true;
const devnet = createMarketFeedRoutes({ fetchImpl: async (url, options) => {
  const { id, method, params } = JSON.parse(options.body);
  rpcCalls.push(new URL(url).hostname + ' ' + method);
  if (url === 'https://api.devnet.solana.com/' && !primaryAvailable) return new Response(null, { status: 503 });
  if (method === 'getGenesisHash') return Response.json({ id, result: 'EtWTRABZaYq6iMfeYKouRu166VU2xqa1wcaWoxPkrZBG' });
  assert.deepEqual(params, ['11111111111111111111111111111111', { commitment: 'finalized', encoding: 'base64' }]);
  return Response.json({ id, result: { context: { slot: 12 }, value: null } });
} });
assert.equal((await devnet(request('/api/aura-feed?market=not-an-address'))).status, 400);
assert.equal((await devnet(request('/api/aura-feed?market=11111111111111111111111111111111&market=duplicate'))).status, 400);
assert.equal(rpcCalls.length, 0);
assert.equal((await devnet(request('/api/aura-feed?market=11111111111111111111111111111111'))).status, 404);
assert.deepEqual(rpcCalls, ['api.devnet.solana.com getGenesisHash', 'api.devnet.solana.com getAccountInfo']);
primaryAvailable = false;
assert.equal((await devnet(request('/api/aura-feed?market=11111111111111111111111111111111'))).status, 404);
assert.deepEqual(rpcCalls.slice(2), ['api.devnet.solana.com getGenesisHash',
  'explorer-api.devnet.solana.com getGenesisHash', 'explorer-api.devnet.solana.com getAccountInfo']);
const offline = createMarketFeedRoutes({ fetchImpl: async () => new Response(null, { status: 503 }) });
const archivedMarket = '5QEvNBULfk5H7VeFCvUM5srkMzrp8qpWEuZRsE3GDUpj';
const archive = { format: 'foundra-aura/verified-market-feed/v1', network: 'solana:devnet', status: 'archived',
  observedAt, markets: [{ market: archivedMarket }] };
const unavailableExample = () => { throw new Error('Unavailable live example'); };
const lookupArchived = () => archive;
assert.deepEqual(await (await offline(request('/api/aura-feed'), unavailableExample, lookupArchived)).json(), archive);
assert.deepEqual(await (await offline(request('/api/aura-feed?market=' + archivedMarket), undefined, lookupArchived)).json(), archive);
assert.equal((await offline(request('/api/aura-feed?market=11111111111111111111111111111111'), undefined, lookupArchived)).status, 503);

let heliusAvailable = true;
const premiumHosts = [];
const key = 'fixture+/secret';
const premium = createMarketFeedRoutes({ heliusApiKey: key, fetchImpl: async (endpoint, options) => {
  const url = new URL(endpoint);
  premiumHosts.push(url.hostname);
  assert.equal(url.searchParams.get('api-key'), url.hostname === 'devnet.helius-rpc.com' ? key : null);
  if (url.hostname === 'devnet.helius-rpc.com' && !heliusAvailable) return new Response(null, { status: 429 });
  const { id, method } = JSON.parse(options.body);
  return Response.json({ id, result: method === 'getGenesisHash' ? 'EtWTRABZaYq6iMfeYKouRu166VU2xqa1wcaWoxPkrZBG' :
    { context: { slot: 12 }, value: null } });
} });
const validLookup = request('/api/aura-feed?market=11111111111111111111111111111111');
const premiumResponse = await premium(validLookup);
assert.equal(premiumResponse.status, 404);
assert.equal((await premiumResponse.text()).includes(key), false);
assert.deepEqual(premiumHosts, ['devnet.helius-rpc.com', 'devnet.helius-rpc.com']);
heliusAvailable = false;
assert.equal((await premium(validLookup)).status, 404);
assert.deepEqual(premiumHosts.slice(2), ['devnet.helius-rpc.com', 'api.devnet.solana.com', 'api.devnet.solana.com']);
console.log('Retired routes, signed pricing replay, finalized records, and Solana RPC fallback passed.');
