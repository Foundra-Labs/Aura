import { auraDevnetGenesis, isAuraMarketAddress, readAuraSettlement, readPublicAuraWagers, readPublishedAuraMarket } from './aura-published-feed.mjs';
import { liveChallengeFeed, liveChallenges } from './aura-live-challenges.js';
import { PROOF_MARKET_BINARY_SHA256, PROOF_MARKET_PROGRAM } from './aura-market-deployment.js';

const retiredPaths = new Set(['/api/market-feeds', '/api/market-evidence', '/api/x-post', '/api/sports-schedule']);
export const marketFeedPaths = new Set([...retiredPaths, '/api/aura-feed', '/api/aura-challenges', '/api/aura-wagers']);
const devnetEndpoints = ['https://api.devnet.solana.com/', 'https://explorer-api.devnet.solana.com/'];
const maximumBody = 1024 * 1024;
const providerTimeout = 4_000;
const freshFor = 30_000;
const usableFor = 5 * 60_000;
const maxPendingLookups = 24;
const maxCachedSettlements = 128;
export const auraFeed = { format: 'foundra-aura/verified-market-feed/v1', network: 'solana:devnet' };
const wagerBoard = { format: 'foundra-aura/wager-board/v1', network: 'solana:devnet' };

function json(body, status = 200) {
  return Response.json(body, { status, headers: {
    'Cache-Control': 'no-store',
    'Access-Control-Allow-Origin': '*',
    'X-Content-Type-Options': 'nosniff',
  } });
}

async function readJson(response) {
  if (!response.ok || !response.body) {
    void response.body?.cancel().catch(() => {});
    throw new Error('Upstream unavailable.');
  }
  const reader = response.body.getReader();
  const decoder = new TextDecoder('utf-8', { fatal: true });
  let total = 0;
  let text = '';
  try {
    for (;;) {
      const { value, done } = await reader.read();
      if (done) break;
      total += value.byteLength;
      if (total > maximumBody) throw new Error('Upstream response exceeds the allowed size.');
      text += decoder.decode(value, { stream: true });
    }
    return JSON.parse(text + decoder.decode());
  } catch (error) {
    void reader.cancel().catch(() => {});
    throw error;
  } finally {
    reader.releaseLock();
  }
}

function sample(fetchSnapshot, now) {
  let latest;
  let pending;
  let retryAt = 0;
  return async (...args) => {
    if ((!latest || now() - latest.at >= freshFor) && now() >= retryAt) {
      const minimumSlot = latest?.slot === undefined ? undefined : latest.slot + 1;
      pending ??= Promise.resolve().then(() => fetchSnapshot(minimumSlot, ...args)).then(snapshot => {
        latest = { at: now(), ...snapshot };
      }, () => {
        retryAt = now() + 10_000;
      }).finally(() => { pending = undefined; });
      await pending;
    }
    if (!latest || now() - latest.at > usableFor) return { status: 'unavailable', observedAt: null, values: [] };
    return {
      status: now() - latest.at < freshFor ? 'fresh' : 'stale',
      observedAt: new Date(latest.at).toISOString(),
      values: latest.values,
    };
  };
}

export function createAuraDevnetReader({ fetchImpl = (...args) => fetch(...args), heliusApiKey, now = Date.now } = {}) {
  const helius = typeof heliusApiKey === 'string' && heliusApiKey.trim()
    ? 'https://devnet.helius-rpc.com/?' + new URLSearchParams({ 'api-key': heliusApiKey.trim() }) : undefined;
  const endpoints = helius ? [helius, ...devnetEndpoints] : devnetEndpoints;
  const verifiedUntil = new Map();
  let rpcId = 0;
  const rpc = (endpoint, signal) => async (method, params) => {
    signal.throwIfAborted();
    const id = ++rpcId;
    const data = await readJson(await fetchImpl(endpoint, {
      redirect: 'manual', signal, method: 'POST', headers: { Accept: 'application/json', 'Content-Type': 'application/json' },
      body: JSON.stringify({ jsonrpc: '2.0', id, method, params }),
    }));
    if (data?.jsonrpc !== '2.0' || data.id !== id || Object.hasOwn(data, 'error') || !Object.hasOwn(data, 'result')) {
      throw new Error('Solana RPC unavailable.');
    }
    return data.result;
  };
  return async function readDevnet(operation) {
    let failure;
    for (const endpoint of endpoints) {
      const signal = AbortSignal.timeout(providerTimeout);
      const request = rpc(endpoint, signal);
      try {
        if (!(verifiedUntil.get(endpoint) > now())) {
          if (await request('getGenesisHash', []) !== auraDevnetGenesis) throw new Error('Expected Solana devnet.');
          verifiedUntil.set(endpoint, now() + freshFor);
        }
        const result = await operation((method, params) => method === 'getGenesisHash'
          ? Promise.resolve(auraDevnetGenesis) : request(method, params));
        signal.throwIfAborted();
        return result;
      } catch (error) {
        verifiedUntil.delete(endpoint);
        failure = error;
      }
    }
    throw failure;
  };
}

function settlementLookup(readDevnet, now) {
  const cached = new Map();
  const pending = new Map();
  return async market => {
    const prior = cached.get(market);
    cached.delete(market);
    if (prior && now() - prior.at < freshFor) {
      cached.set(market, prior);
      return prior;
    }
    if (pending.has(market)) return pending.get(market);
    if (pending.size >= maxPendingLookups) throw new Error('Too many pending Aura market reads.');
    const task = readDevnet(request => readAuraSettlement(market, request)).then(result => {
      const observed = { ...result, at: now() };
      if (observed.status === 'settled') {
        cached.set(market, observed);
        if (cached.size > maxCachedSettlements) cached.delete(cached.keys().next().value);
      }
      return observed;
    }).finally(() => { pending.delete(market); });
    pending.set(market, task);
    return task;
  };
}

const sha256 = value => typeof value === 'string' && /^[0-9a-f]{64}$/.test(value);
const u64 = value => typeof value === 'string' && /^(0|[1-9][0-9]{0,19})$/.test(value) && BigInt(value) < (1n << 64n);

function validArchivedSettlement(row) {
  const stateByOutcome = { yes: 'paid-yes', no: 'paid-no', void: 'refunded-void' };
  return isAuraMarketAddress(row?.market) && row.program === PROOF_MARKET_PROGRAM &&
    row.binarySha256 === PROOF_MARKET_BINARY_SHA256 && row.verification === 'pinned-program-and-finalized-account' &&
    u64(row.settlementSlot) && u64(row.observedSlot) && BigInt(row.settlementSlot) <= BigInt(row.observedSlot) &&
    ['yes', 'no', 'void'].includes(row.outcome) && row.state === stateByOutcome[row.outcome] &&
    sha256(row.termsSha256) && sha256(row.evidenceSha256) && [2, 3].includes(row.publisherCount) &&
    u64(row.payoutLamports?.yes) && u64(row.payoutLamports?.no) &&
    typeof row.title === 'string' && row.proofPath === '/markets/example.json';
}

export function createMarketFeedRoutes({ fetchImpl, now = () => Date.now(), heliusApiKey, publicWagers = '' } = {}) {
  const publicMarkets = [...new Set(publicWagers.split(',').map(address => address.trim()).filter(isAuraMarketAddress))].slice(0, 20);
  const readDevnet = createAuraDevnetReader({ fetchImpl, heliusApiKey, now });
  const lookup = settlementLookup(readDevnet, now);
  const auraSample = sample(async (minimumSlot, loadExample) => {
    const example = await loadExample();
    const market = await readDevnet(request => readPublishedAuraMarket(example, request, minimumSlot));
    return { slot: Number(market.observedSlot), values: [market] };
  }, now);
  const boardSample = sample(minimumSlot => publicMarkets.length
    ? readDevnet(request => readPublicAuraWagers(publicMarkets, request, minimumSlot)) : { values: [] }, now);
  const challengeSample = sample(minimumSlot => readDevnet(async request => {
    const config = minimumSlot === undefined ? { commitment: 'finalized' } : { commitment: 'finalized', minContextSlot: minimumSlot };
    const slot = await request('getSlot', [config]);
    if (slot < (minimumSlot ?? 0) || !liveChallenges(slot).length) throw new Error('Invalid finalized slot.');
    return { slot, values: [slot] };
  }), now);

  async function archivedSettlement(loadArchive, market) {
    if (!loadArchive) return null;
    const feed = await Promise.resolve().then(loadArchive).catch(() => null);
    const observedAt = typeof feed?.observedAt === 'string' && Date.parse(feed.observedAt);
    if (feed?.format !== auraFeed.format || feed.network !== auraFeed.network || feed.status !== 'archived' ||
        !Number.isFinite(observedAt) || new Date(observedAt).toISOString() !== feed.observedAt ||
        !Array.isArray(feed.markets) || feed.markets.length !== 1 || !validArchivedSettlement(feed.markets[0]) ||
        (market && feed.markets[0].market !== market)) return null;
    return json(feed);
  }

  return async function marketFeed(request, loadExample, loadArchive) {
    const url = new URL(request.url);
    if (retiredPaths.has(url.pathname)) {
      return json({ error: 'This endpoint has been retired.', code: 'retired' }, 410);
    }
    if (request.method !== 'GET') return json({ error: 'Use GET.' }, 405);
    if (url.pathname === '/api/aura-wagers') {
      if (url.searchParams.size) return json({ error: 'The public wager board has no filters.' }, 400);
      const { values: wagers, ...status } = await boardSample();
      return json({ ...wagerBoard, ...status, wagers }, status.status === 'unavailable' ? 503 : 200);
    }
    if (url.pathname === '/api/aura-challenges') {
      if (url.searchParams.size) return json({ error: 'Use the base challenge feed URL.' }, 400);
      const { values: [slot = null], ...status } = await challengeSample();
      return json({ format: liveChallengeFeed, network: 'solana:devnet', ...status,
        finalizedSlot: slot, challenges: liveChallenges(slot) }, slot === null ? 503 : 200);
    }
    if (url.pathname === '/api/aura-feed') {
      if (url.searchParams.size) {
        const market = url.searchParams.get('market');
        if (url.searchParams.size !== 1 || !isAuraMarketAddress(market)) {
          return json({ error: 'Provide one Aura devnet market address.', code: 'invalid_market' }, 400);
        }
        const result = await lookup(market).catch(() => null);
        if (result?.status === 'settled') {
          return json({ ...auraFeed, status: 'fresh', observedAt: new Date(result.at).toISOString(), markets: [result.settlement] });
        }
        const archive = await archivedSettlement(loadArchive, market);
        if (archive) return archive;
        if (result?.status === 'not_found') return json({ error: 'No Aura account found at this address.', code: 'not_found' }, 404);
        if (result?.status === 'pending') return json({ error: 'This Aura market is awaiting settlement.', code: 'pending' }, 409);
        return json({ error: 'The Aura devnet record could not be verified.', code: 'unavailable' }, 503);
      }
      const { values, ...status } = await auraSample(loadExample);
      if (status.status === 'unavailable') {
        const archive = await archivedSettlement(loadArchive);
        if (archive) return archive;
      }
      return json({ ...auraFeed, ...status, markets: values }, status.status === 'unavailable' ? 503 : 200);
    }
    return json({ error: 'Feed not found.' }, 404);
  };
}
