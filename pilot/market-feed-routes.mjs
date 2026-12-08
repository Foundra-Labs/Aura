import { listSourceMarkets, providers, readOpenSourceMarket, readSourceEvidence, SourceEvidenceError } from './market-sources.mjs';
import { auraDevnetGenesis, isAuraMarketAddress, readAuraSettlement, readPublicAuraWagers, readPublishedAuraMarket } from './aura-published-feed.mjs';
import { liveChallengeFeed, liveChallenges } from './aura-live-challenges.js';
import { sourceIdValid, validSourcePin } from './market-source-pin.js';

export const marketFeedPaths = new Set(['/api/market-feeds', '/api/market-evidence', '/api/aura-feed', '/api/aura-challenges', '/api/aura-wagers']);
const devnetEndpoints = ['https://api.devnet.solana.com/', 'https://explorer-api.devnet.solana.com/'];
const maximumBody = 1024 * 1024;
const freshFor = 30_000;
const usableFor = 5 * 60_000;
const auraFeed = { format: 'foundra-aura/verified-market-feed/v1', network: 'solana:devnet' };
const wagerBoard = { format: 'foundra-aura/wager-board/v1', network: 'solana:devnet' };

export function enabledMarketSources(value) {
  const configured = typeof value === 'string' ? value.split(',').map(source => source.trim()) : [];
  return Object.keys(providers).filter(source => configured.includes(source));
}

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

export function createMarketFeedRoutes({ fetchImpl = (...args) => fetch(...args), now = () => Date.now(),
  enabledSources = [], heliusApiKey, publicWagers = '' } = {}) {
  const enabled = new Set(enabledSources);
  const publicMarkets = [...new Set(publicWagers.split(',').map(address => address.trim()).filter(isAuraMarketAddress))].slice(0, 20);
  const helius = typeof heliusApiKey === 'string' && heliusApiKey.trim()
    ? 'https://devnet.helius-rpc.com/?' + new URLSearchParams({ 'api-key': heliusApiKey.trim() }) : undefined;
  const endpoints = helius ? [helius, ...devnetEndpoints] : devnetEndpoints;
  const disabled = () => json({ error: 'This venue source is paused.', code: 'source_disabled' }, 503);
  const fetchJson = async (url, options) => readJson(await fetchImpl(url, {
    redirect: 'manual', signal: AbortSignal.timeout(7500), ...options,
    headers: { Accept: 'application/json', ...options?.headers },
  }));
  const sourceSamples = Object.entries(providers).map(([source, provider]) => ({
    source, name: provider.name,
    read: enabled.has(source) ? sample(async () => listSourceMarkets(source, await fetchJson(provider.list)), now) :
      async () => ({ status: 'disabled', observedAt: null, values: [] }),
  }));
  let rpcId = 0;
  const rpc = endpoint => async (method, params) => {
    const id = ++rpcId;
    const data = await fetchJson(endpoint, { method: 'POST', headers: { 'Content-Type': 'application/json' },
      body: JSON.stringify({ jsonrpc: '2.0', id, method, params }) });
    if (data.id !== id || data.error || data.result === undefined) throw new Error('Solana RPC unavailable.');
    return data.result;
  };
  async function readDevnet(operation) {
    let failure;
    for (const endpoint of endpoints) {
      try { return await operation(rpc(endpoint)); }
      catch (error) { failure = error; }
    }
    throw failure;
  }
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
    if (url.pathname === '/api/market-feeds') {
      if (url.searchParams.size) {
        if (url.searchParams.size !== 2 || !url.searchParams.has('source') || !url.searchParams.has('id')) {
          return json({ error: 'Provide one venue and one exact market ID.' }, 400);
        }
        const source = url.searchParams.get('source');
        const id = url.searchParams.get('id');
        if (!sourceIdValid(source, id)) return json({ error: 'Enter an exact supported market ID.' }, 400);
        if (!enabled.has(source)) return disabled();
        try {
          const market = await readOpenSourceMarket(source, id, fetchJson);
          return json({ format: 'foundra-aura/market-quote/v1', observedAt: new Date(now()).toISOString(), market });
        } catch (error) {
          if (!(error instanceof SourceEvidenceError)) return json({ error: 'The venue quote is unavailable. Try again later.' }, 503);
          if (error.code === 'invalid_pin') return json({ error: 'Enter an exact supported market ID.' }, 400);
          return json({ error: 'The venue did not return the requested open binary market.' }, 409);
        }
      }
      const snapshots = await Promise.all(sourceSamples.map(async ({ source, name, read }) => {
        const { values, ...status } = await read();
        return { source, name, ...status, markets: values };
      }));
      return json({ format: 'foundra-aura/market-feeds/v1', providers: snapshots });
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
    if (url.pathname === '/api/market-evidence') {
      const names = ['source', 'id', 'rulesSha256'];
      if ([...url.searchParams].length !== names.length || names.some(name => url.searchParams.getAll(name).length !== 1)) {
        return json({ error: 'Provide one exact source, market ID, and rules hash.', code: 'invalid_pin' }, 400);
      }
      const pin = { version: 1, ...Object.fromEntries(url.searchParams) };
      if (validSourcePin(pin) && !enabled.has(pin.source)) return disabled();
      try {
        return json({ ...await readSourceEvidence(pin, fetchJson), observedAt: new Date(now()).toISOString() });
      } catch (error) {
        if (!(error instanceof SourceEvidenceError)) return json({ error: 'The source is unavailable. Try again later.', code: 'unavailable' }, 503);
        const errors = {
          invalid_pin: [400, 'Provide a supported source, market ID, and rules hash.'],
          market_mismatch: [409, 'The source no longer serves the committed market.'],
          rules_changed: [409, 'The source rules differ from the committed terms.'],
          pending: [409, 'The source has not published a supported final result.'],
        };
        const [status, message] = errors[error.code];
        return json({ error: message, code: error.code }, status);
      }
    }
    return json({ error: 'Feed not found.' }, 404);
  };
}
