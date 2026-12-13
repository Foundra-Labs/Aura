export const referencePricesPath = '/api/aura-reference-prices';
export const referencePricesFormat = 'foundra-aura/reference-prices/v1';

const attribution = {
  name: 'CoinGecko',
  url: 'https://www.coingecko.com/',
  text: 'Data provided by CoinGecko',
};
const catalog = [
  { id: 'solana', symbol: 'sol', label: 'SOL', name: 'Solana' },
  { id: 'bitcoin', symbol: 'btc', label: 'BTC', name: 'Bitcoin' },
  { id: 'ethereum', symbol: 'eth', label: 'ETH', name: 'Ethereum' },
];
const marketQuery = new URLSearchParams({
  vs_currency: 'usd',
  ids: catalog.map(asset => asset.id).join(','),
  order: 'market_cap_desc',
  per_page: String(catalog.length),
  page: '1',
  sparkline: 'false',
  price_change_percentage: '24h',
});
const demoEndpoint = `https://api.coingecko.com/api/v3/coins/markets?${marketQuery}`;
const proEndpoint = `https://pro-api.coingecko.com/api/v3/coins/markets?${marketQuery}`;
const userAgent = 'foundra-aura/1.0';
const freshFor = 60_000;
const staleFor = 15 * 60_000;
const retryAfter = 30_000;
const timeoutMs = 8_000;
const maximumBody = 128 * 1024;

export function coinGeckoDemoKey(value) {
  if (typeof value !== 'string') return '';
  const key = value.trim();
  return /^[A-Za-z0-9_-]{8,128}$/.test(key) ? key : '';
}

function json(body, status = 200) {
  return Response.json(body, { status, headers: {
    'Cache-Control': 'no-store',
    'Access-Control-Allow-Origin': '*',
    'X-Content-Type-Options': 'nosniff',
  } });
}

function finiteIn(value, minimum, maximum) {
  return typeof value === 'number' && Number.isFinite(value) && value >= minimum && value <= maximum;
}

function optionalUsd(value) {
  return finiteIn(value, 0, 1e15) ? value : undefined;
}

function sourceUpdatedAt(value) {
  if (typeof value !== 'string') return undefined;
  const time = Date.parse(value);
  if (!Number.isFinite(time)) return undefined;
  const iso = new Date(time).toISOString();
  return value === iso || value === iso.replace('.000Z', 'Z') ? iso : undefined;
}

export function parseCoinGeckoMarkets(payload) {
  if (!Array.isArray(payload)) return [];
  const byId = new Map();
  for (const row of payload) {
    if (row && typeof row === 'object' && typeof row.id === 'string' && !byId.has(row.id)) byId.set(row.id, row);
  }
  const assets = [];
  for (const spec of catalog) {
    const row = byId.get(spec.id);
    if (!row || row.symbol !== spec.symbol || row.name !== spec.name || !finiteIn(row.current_price, 1e-12, 1e12)) continue;
    const asset = {
      id: spec.id,
      symbol: spec.label,
      name: spec.name,
      priceUsd: row.current_price,
    };
    if (row.price_change_percentage_24h === null) asset.change24hPercent = null;
    else if (finiteIn(row.price_change_percentage_24h, -100, 1e6)) asset.change24hPercent = row.price_change_percentage_24h;
    const marketCapUsd = optionalUsd(row.market_cap);
    const volume24hUsd = optionalUsd(row.total_volume);
    if (marketCapUsd !== undefined) asset.marketCapUsd = marketCapUsd;
    if (volume24hUsd !== undefined) asset.volume24hUsd = volume24hUsd;
    if (Number.isInteger(row.market_cap_rank) && row.market_cap_rank >= 1 && row.market_cap_rank <= 10_000) {
      asset.marketCapRank = row.market_cap_rank;
    }
    const updated = sourceUpdatedAt(row.last_updated);
    if (updated) asset.sourceUpdatedAt = updated;
    assets.push(asset);
  }
  return assets;
}

async function readPayload(response) {
  if (!response.body) throw new Error('empty');
  const reader = response.body.getReader();
  const decoder = new TextDecoder('utf-8', { fatal: true });
  let total = 0;
  let text = '';
  try {
    for (;;) {
      const { value, done } = await reader.read();
      if (done) break;
      total += value.byteLength;
      if (total > maximumBody) throw new Error('oversized');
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

function envelope(status, observedAt, assets, reason) {
  return {
    format: referencePricesFormat,
    source: 'coingecko',
    attribution,
    vsCurrency: 'usd',
    status,
    observedAt,
    ...(reason ? { reason } : {}),
    assets,
  };
}

// Re-evaluate on every read. A successful HTTP refresh can return an old observation.
function priceSnapshot(cached, now, lastReason) {
  const assets = [];
  const withheld = [];
  for (const asset of cached.assets) {
    const updated = Date.parse(asset.sourceUpdatedAt);
    const age = now - updated;
    // A timestamp in the future at retrieval must not age into a trusted value.
    if (!Number.isFinite(updated) || updated > cached.at) {
      withheld.push({ symbol: asset.symbol, reason: 'unknown_time' });
    } else if (age > staleFor) {
      withheld.push({ symbol: asset.symbol, reason: 'expired', sourceUpdatedAt: asset.sourceUpdatedAt });
    } else {
      assets.push({ ...asset, sourceStatus: age < freshFor ? 'fresh' : 'stale' });
    }
  }
  const cachedAfterFailure = now - cached.at >= freshFor;
  const stale = cachedAfterFailure || withheld.length > 0 || assets.some(asset => asset.sourceStatus === 'stale');
  const status = !assets.length ? 'unavailable' : stale ? 'stale' : 'fresh';
  const reason = cachedAfterFailure ? lastReason : stale ? 'source_time' : undefined;
  const body = envelope(status, new Date(cached.at).toISOString(), assets, reason);
  if (withheld.length) body.withheld = withheld;
  return json(body, assets.length ? 200 : 503);
}

export function createReferencePriceRoute({ fetchImpl = (...args) => fetch(...args), apiKey = '', now = Date.now } = {}) {
  const demoKey = coinGeckoDemoKey(apiKey);
  let cached;
  let pending;
  let retryAt = 0;
  let lastReason = 'unavailable';

  async function fetchMarkets(url, keyHeader) {
    const headers = { Accept: 'application/json', 'User-Agent': userAgent, ...keyHeader };
    return fetchImpl(url, {
      method: 'GET',
      redirect: 'manual',
      headers,
      signal: AbortSignal.timeout(timeoutMs),
    });
  }

  async function load() {
    let response = await fetchMarkets(demoKey ? proEndpoint : demoEndpoint,
      demoKey ? { 'x-cg-pro-api-key': demoKey } : {});
    if (demoKey && (response.status === 400 || response.status === 401)) {
      await response.body?.cancel().catch(() => {});
      response = await fetchMarkets(demoEndpoint, { 'x-cg-demo-api-key': demoKey });
    }
    if (response.status === 429) {
      await response.body?.cancel().catch(() => {});
      const error = new Error('rate_limited');
      error.reason = 'rate_limited';
      throw error;
    }
    if (!response.ok) {
      await response.body?.cancel().catch(() => {});
      throw new Error('upstream');
    }
    const assets = parseCoinGeckoMarkets(await readPayload(response));
    if (!assets.length) throw new Error('unusable');
    return assets;
  }

  return async function referencePrices(request) {
    const url = new URL(request.url);
    if (url.pathname !== referencePricesPath) return json({ error: 'Feed not found.' }, 404);
    if (request.method !== 'GET') return json({ error: 'Use GET.' }, 405);
    if (url.searchParams.size) return json({ error: 'The reference price feed has no filters.' }, 400);
    const time = now();
    if (!(cached && time - cached.at < freshFor) && time >= retryAt) {
      pending ??= load().then(assets => {
        cached = { at: now(), assets };
        lastReason = 'unavailable';
      }, error => {
        retryAt = now() + retryAfter;
        lastReason = error?.reason === 'rate_limited' ? 'rate_limited' : 'unavailable';
      }).finally(() => { pending = undefined; });
      await pending;
    } else if (pending) {
      await pending;
    }
    const observed = now();
    if (cached && observed >= cached.at && observed - cached.at <= staleFor) {
      return priceSnapshot(cached, observed, lastReason);
    }
    return json(envelope('unavailable', null, [], lastReason), 503);
  };
}
