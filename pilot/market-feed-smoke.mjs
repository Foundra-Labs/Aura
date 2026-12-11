import assert from 'node:assert/strict';
import { createHash } from 'node:crypto';
import { readFileSync } from 'node:fs';
import { listSourceMarkets, readSourceEvidence } from './market-sources.mjs';
import { createMarketFeedRoutes, enabledMarketSources, marketFeedPaths } from './market-feed-routes.mjs';
import { upcomingEvidencePath, upcomingFeedPath } from './aura-upcoming-evidence-route.mjs';
import { marketTerms, templates } from './aura-market-catalog.js';
import { liveChallengeFeed, liveChallenges } from './aura-live-challenges.js';
import { sameVenueTerms, venueSchedule } from './market-source-pin.js';
import { americanOdds, publishedLine, readWagerPricing, splitMoneyline, wagerPricing } from './aura-moneyline.js';
import { PROOF_MARKET_BINARY_SHA256, PROOF_MARKET_PROGRAM } from './aura-market-deployment.js';

const guide = JSON.parse(readFileSync(new URL('./aura-agent-guide.json', import.meta.url), 'utf8'));
const example = JSON.parse(readFileSync(new URL('./aura-market-example.json', import.meta.url), 'utf8'));
assert.equal(guide.program.address, PROOF_MARKET_PROGRAM);
assert.equal(guide.program.binarySha256, PROOF_MARKET_BINARY_SHA256);
assert.equal(guide.example.market, example.market);
assert.deepEqual(new Set(guide.readEndpoints.map(endpoint => endpoint.path)),
  new Set([...marketFeedPaths, upcomingEvidencePath, upcomingFeedPath]));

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

const condition = '0x' + 'ab'.repeat(32);
const poly = {
  id: '101', active: true, closed: false, conditionId: condition, question: 'Will this synthetic market resolve Yes?',
  description: 'Use the named source.', resolutionSource: 'https://example.test/', outcomes: '["Yes","No"]',
  outcomePrices: '["0.9999","0.0001"]', slug: 'synthetic-market',
};
const kalshi = {
  ticker: 'KXTEST-27JAN', market_type: 'binary', title: 'Synthetic threshold', status: 'active',
  rules_primary: 'Use the first published value.', rules_secondary: 'Use UTC.', yes_bid_dollars: '0.3450', yes_ask_dollars: '0.3600',
  last_price_dollars: '0.3500', close_time: '2027-01-31T15:00:00Z',
  expected_expiration_time: '2027-01-31T18:00:00Z', latest_expiration_time: '2027-02-01T18:00:00Z',
};
const [pm] = await listSourceMarkets('polymarket', [poly]);
const [ks] = await listSourceMarkets('kalshi', { markets: [kalshi] });
assert.deepEqual(pm.quote, { kind: 'indication', yesBps: 9999, noBps: 1 });
assert.deepEqual(ks.quote, { kind: 'book', yesBidBps: 3450, yesAskBps: 3600, lastBps: 3500 });
assert.deepEqual(venueSchedule(ks), { closesAt: '2027-01-31T15:00:00.000Z',
  expectedResolutionAt: '2027-01-31T18:00:00.000Z', expiresAt: '2027-02-01T18:00:00.000Z' });
assert.equal(ks.terms, undefined, 'Venue rules are committed by hash without returning their full text.');
assert.equal((await listSourceMarkets('kalshi', { markets: [
  ...Array.from({ length: 8 }, (_, index) => ({ ...kalshi, ticker: `KXUNTRADED-${index}`, last_price_dollars: '0.0000' })), kalshi,
] }))[0].id, ks.id);
assert.equal((await listSourceMarkets('kalshi', { markets: [{ ...kalshi, market_type: 'scalar' }] })).length, 0);
assert.equal((await listSourceMarkets('polymarket', [{ ...poly, outcomes: '["YES","NO","OTHER"]' }])).length, 0);
assert.equal((await listSourceMarkets('polymarket', [{ ...poly, resolutionSource: 'x'.repeat(2001) }])).length, 0);
const pin = row => ({ version: 1, source: row.source, id: row.id, rulesSha256: row.rulesSha256 });
const observedAt = '2026-12-07T10:00:00.000Z';
const moneyline = publishedLine(ks.source, ks.quote, observedAt);
assert.deepEqual(moneyline, { kind: 'last-trade', yesBps: 3500, observedAt });
assert.equal(publishedLine(ks.source, { ...ks.quote, lastBps: null }, observedAt), null);
assert.equal(publishedLine(pm.source, pm.quote, observedAt).yesBps, 9999);
assert.deepEqual(splitMoneyline(2_000_000n, moneyline.yesBps), { yes: 700_000n, no: 1_300_000n });
assert.deepEqual(splitMoneyline(3n, 5000), { yes: 2n, no: 1n });
assert.equal(splitMoneyline(2n, 9999), null);
assert.equal(splitMoneyline(1n << 64n, 5000), null);
assert.equal(americanOdds(700_000n, 1_300_000n), '+186');
assert.equal(americanOdds(1_300_000n, 700_000n), '-186');
const pricing = wagerPricing(pin(ks), moneyline, 700_000n, 1_300_000n);
assert.equal(pricing.mode, 'published');
const priced = marketTerms(templates[0], ks.title, ks.sourceUrl, undefined, pin(ks), pricing);
assert.deepEqual(readWagerPricing(priced, 700_000n, 1_300_000n), pricing);
assert.throws(() => readWagerPricing(priced, 700_001n, 1_299_999n), /does not match/);
assert.equal(wagerPricing(pin(ks), moneyline, 700_001n, 1_299_999n).mode, 'override');
assert.deepEqual(wagerPricing(undefined, undefined, 1n, 3n), { version: 1, mode: 'custom' });
const terms = JSON.parse(marketTerms(templates[0], pm.title, pm.sourceUrl, undefined, pin(pm)));
assert.deepEqual(terms.marketSource, pin(pm));
const scheduledPin = { ...pin(ks), schedule: venueSchedule(ks) };
const scheduled = JSON.parse(marketTerms(templates[0], ks.title, ks.sourceUrl, undefined, scheduledPin));
assert.deepEqual(scheduled.marketSource, scheduledPin);
const amended = { ...ks, expiresAt: '2027-02-02T18:00:00.000Z' };
assert.equal(sameVenueTerms(scheduledPin, ks), true);
assert.equal(sameVenueTerms(scheduledPin, amended), false);
assert.equal(sameVenueTerms(pin(ks), amended), true, 'Previously signed wagers without the schedule remain reviewable.');
assert.throws(() => marketTerms(templates[0], ks.title, ks.sourceUrl, undefined,
  { ...scheduledPin, schedule: { closesAt: 'tomorrow' } }), /rules hash/);
assert.throws(() => marketTerms(templates[0], pm.title, pm.sourceUrl, undefined, { ...pin(pm), id: 'https://test.invalid' }));

const resolved = { ...poly, closed: true, umaResolutionStatus: 'resolved' };
const finalKalshi = { ...kalshi, status: 'finalized', result: 'no', settlement_ts: '2026-12-07T09:01:49.066708Z' };
const clob = { condition_id: condition, closed: true, tokens: [{ outcome: 'Yes', winner: false }, { outcome: 'No', winner: true }] };
const gammaOnly = { ...resolved, outcomePrices: '["1","0"]' };
const first = await readSourceEvidence(pin(pm), async url => url.includes('clob.') ? clob : gammaOnly);
assert.equal(first.verdict, 'no', 'The explicit winning token is authoritative even if the displayed prices differ.');
assert.equal(createHash('sha256').update(first.document).digest('hex'), first.evidenceSha256);
assert.deepEqual(await readSourceEvidence(pin(pm), async url => url.includes('clob.') ? clob : resolved), first);
assert.equal((await readSourceEvidence(pin(ks), async () => ({ market: finalKalshi }))).verdict, 'no');
await assert.rejects(readSourceEvidence(pin(pm), async () => poly), { code: 'pending' });
await assert.rejects(readSourceEvidence(pin(pm), async () => ({ ...resolved, umaResolutionStatus: 'disputed' })), { code: 'pending' });
await assert.rejects(readSourceEvidence(pin(pm), async url => url.includes('clob.') ? { ...clob, condition_id: '0x' + 'cd'.repeat(32) } : resolved),
  { code: 'pending' });
await assert.rejects(readSourceEvidence(pin(pm), async url => url.includes('clob.')
  ? { ...clob, tokens: clob.tokens.map(token => ({ ...token, winner: true })) } : resolved), { code: 'pending' });
await assert.rejects(readSourceEvidence(pin(pm), async () => ({ ...resolved, description: 'Revised rules.' })), { code: 'rules_changed' });
await assert.rejects(readSourceEvidence(pin(ks), async () => ({ market: { ...finalKalshi, status: 'active' } })), { code: 'pending' });
await assert.rejects(readSourceEvidence(pin(ks), async () => ({ market: { ...finalKalshi, ticker: 'KXOTHER' } })), { code: 'market_mismatch' });
await assert.rejects(readSourceEvidence({ ...pin(ks), id: 'https://example.test' },
  () => assert.fail('The service must never fetch a caller-selected URL.')), { code: 'invalid_pin' });

let now = 1_800_000_000_000;
let polymarketCalls = 0;
let kalshiCalls = 0;
let broken = false;
const fetchImpl = async (url, { redirect }) => {
  assert.equal(redirect, 'manual');
  if (url.includes('gamma-api.')) {
    polymarketCalls += 1;
    return broken ? new Response(null, { status: 503 }) : Response.json([poly]);
  }
  assert.ok(url.includes('kalshi.com'));
  kalshiCalls += 1;
  return Response.json(url.endsWith('/' + kalshi.ticker) ? { market: kalshi } : { markets: [kalshi] });
};
const app = createMarketFeedRoutes({ enabledSources: ['polymarket', 'kalshi'], now: () => now, fetchImpl });
const get = () => app(new Request('https://example.test/api/market-feeds'));
const [fresh1, fresh2] = await Promise.all([get(), get()]);
assert.deepEqual(await fresh1.json(), await fresh2.json());
assert.equal(polymarketCalls, 1);
assert.equal(kalshiCalls, 1);
broken = true;
now += 30_000;
let value = await (await get()).json();
assert.deepEqual(value.providers.map(provider => provider.status), ['stale', 'fresh']);
assert.equal(value.providers[0].markets.length, 1);
now += 271_000;
value = await (await get()).json();
assert.deepEqual(value.providers.map(provider => provider.status), ['unavailable', 'fresh']);
assert.equal(value.providers[0].markets.length, 0);
const request = path => new Request('https://example.test' + path);
assert.deepEqual(enabledMarketSources(undefined), []);
assert.deepEqual(enabledMarketSources('polymarket, kalshi, kalshi, unknown'), ['polymarket', 'kalshi']);
const paused = createMarketFeedRoutes({ fetchImpl: () => assert.fail('Paused providers cannot be contacted.') });
assert.deepEqual((await (await paused(request('/api/market-feeds'))).json()).providers.map(item => item.status), ['disabled', 'disabled']);
assert.equal((await paused(request(`/api/market-feeds?source=kalshi&id=${kalshi.ticker}`))).status, 503);
const pausedProof = await paused(request(`/api/market-evidence?source=kalshi&id=${kalshi.ticker}&rulesSha256=${ks.rulesSha256}`));
assert.equal((await pausedProof.json()).code, 'source_disabled');
const exact = await app(request('/api/market-feeds?source=kalshi&id=' + kalshi.ticker));
assert.equal(exact.status, 200);
assert.deepEqual(await exact.json(), { format: 'foundra-aura/market-quote/v1', observedAt: new Date(now).toISOString(), market: ks });
const beforeInvalid = kalshiCalls;
assert.equal((await app(request('/api/market-feeds?source=kalshi&id=https://example.test'))).status, 400);
assert.equal(kalshiCalls, beforeInvalid);
const rejected = await app(request('/api/market-evidence?source=kalshi&source=polymarket&id=101'));
assert.equal(rejected.status, 400);
assert.equal((await app(new Request('https://example.test/api/market-feeds', { method: 'POST' }))).status, 405);
assert.equal((await app(request('/api/aura-feed'), () => { throw new Error('Unavailable archive'); })).status, 503);
let challengeNow = now;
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
console.log('Market sources passed permission gating, exact schedule and rule pinning, finality, and Solana RPC fallback.');
