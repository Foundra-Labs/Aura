import { auraDevnetGenesis, isAuraMarketAddress, readAuraSettlement, readPublicAuraWagers, readPublishedAuraMarket } from './aura-published-feed.mjs';
import { liveChallengeFeed, liveChallenges } from './aura-live-challenges.js';

const retiredPaths = new Set(['/api/market-feeds', '/api/market-evidence', '/api/x-post', '/api/sports-schedule']);
export const marketFeedPaths = new Set([...retiredPaths, '/api/aura-feed', '/api/aura-challenges', '/api/aura-wagers']);
const devnetEndpoints = ['https://api.devnet.solana.com/', 'https://explorer-api.devnet.solana.com/'];
const maximumBody = 1024 * 1024;
const freshFor = 30_000;
const usableFor = 5 * 60_000;
const auraFeed = { format: 'foundra-aura/verified-market-feed/v1', network: 'solana:devnet' };
const wagerBoard = { format: 'foundra-aura/wager-board/v1', network: 'solana:devnet' };

function json(body, status = 200) {
  return Response.json(body, { status, headers: {
    'Cache-Control': 'no-store',
    'Access-Control-Allow-Origin': '*',
    'X-Content-Type-Options': 'nosniff',
  } });
}

async function readJson(response) {
  if (!response.ok || !response.body) throw new Error('Upstream unavailable.');
  const reader = response.body.getReader();
  const decoder = new TextDecoder();
  let total = 0;
  let text = '';
  try {
    for (;;) {
      const { value, done } = await reader.read();
      if (done) break;
      total += value.byteLength;
      if (total > maximumBody) {
        await reader.cancel();
        throw new Error('Upstream response exceeds the allowed size.');
      }
      text += decoder.decode(value, { stream: true });
    }
    return JSON.parse(text + decoder.decode());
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
      pending ??= Promise.resolve().then(() => fetchSnapshot(...args)).then(values => {
        latest = { at: now(), values };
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

export function createAuraDevnetReader({ fetchImpl = (...args) => fetch(...args), heliusApiKey } = {}) {
  const helius = typeof heliusApiKey === 'string' && heliusApiKey.trim()
    ? 'https://devnet.helius-rpc.com/?' + new URLSearchParams({ 'api-key': heliusApiKey.trim() }) : undefined;
  const endpoints = helius ? [helius, ...devnetEndpoints] : devnetEndpoints;
  const fetchJson = async (url, options) => readJson(await fetchImpl(url, {
    redirect: 'manual', signal: AbortSignal.timeout(7500), ...options,
    headers: { Accept: 'application/json', ...options?.headers },
  }));
  let rpcId = 0;
  const rpc = endpoint => async (method, params) => {
    const id = ++rpcId;
    const data = await fetchJson(endpoint, { method: 'POST', headers: { 'Content-Type': 'application/json' },
      body: JSON.stringify({ jsonrpc: '2.0', id, method, params }) });
    if (data.id !== id || data.error || data.result === undefined) throw new Error('Solana RPC unavailable.');
    return data.result;
  };
  return async function readDevnet(operation) {
    let failure;
    for (const endpoint of endpoints) {
      try { return await operation(rpc(endpoint)); }
      catch (error) { failure = error; }
    }
    throw failure;
  };
}

export function createMarketFeedRoutes({ fetchImpl, now = () => Date.now(), heliusApiKey, publicWagers = '' } = {}) {
  const publicMarkets = [...new Set(publicWagers.split(',').map(address => address.trim()).filter(isAuraMarketAddress))].slice(0, 20);
  const readDevnet = createAuraDevnetReader({ fetchImpl, heliusApiKey });
  const auraSample = sample(async loadExample => {
    const example = await loadExample();
    return [await readDevnet(request => readPublishedAuraMarket(example, request))];
  }, now);
  const boardSample = sample(() => readDevnet(request => readPublicAuraWagers(publicMarkets, request)), now);
  const challengeSample = sample(() => readDevnet(async request => {
    if (await request('getGenesisHash', []) !== auraDevnetGenesis) throw new Error('Expected Solana devnet.');
    const slot = await request('getSlot', [{ commitment: 'finalized' }]);
    if (!liveChallenges(slot).length) throw new Error('Invalid finalized slot.');
    return [slot];
  }), now);

  async function archivedSettlement(loadArchive, market) {
    if (!loadArchive) return null;
    const feed = await loadArchive();
    if (feed?.format !== auraFeed.format || feed.network !== auraFeed.network || feed.status !== 'archived' ||
        !Number.isFinite(Date.parse(feed.observedAt)) || feed.markets?.length !== 1 ||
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
        try {
          const { status, settlement } = await readDevnet(request => readAuraSettlement(market, request));
          if (status === 'not_found') return json({ error: 'No Aura account found at this address.', code: status }, 404);
          if (status === 'pending') return json({ error: 'This Aura market is awaiting settlement.', code: status }, 409);
          return json({ ...auraFeed, status: 'fresh', observedAt: new Date(now()).toISOString(), markets: [settlement] });
        } catch {
          return await archivedSettlement(loadArchive, market) ??
            json({ error: 'The Aura devnet record could not be verified.', code: 'unavailable' }, 503);
        }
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
