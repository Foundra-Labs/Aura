const format = 'foundra-aura/reference-prices/v1';
const path = '/api/aura-reference-prices';
const root = document.getElementById('reference-prices');
const list = document.getElementById('reference-price-list');
const status = document.getElementById('reference-prices-status');
const known = new Map([
  ['solana', 'SOL'],
  ['bitcoin', 'BTC'],
  ['ethereum', 'ETH'],
]);

function formatUsd(value) {
  let digits = 2;
  if (value < 1) digits = 4;
  if (value < 0.01) digits = 6;
  if (value < 0.0001) digits = 8;
  return new Intl.NumberFormat('en-US', {
    style: 'currency', currency: 'USD', minimumFractionDigits: 2, maximumFractionDigits: digits,
  }).format(value);
}

function formatCompact(value) {
  return new Intl.NumberFormat('en-US', {
    style: 'currency', currency: 'USD', notation: 'compact', maximumFractionDigits: 2,
  }).format(value);
}

function formatChange(value) {
  const rounded = value.toLocaleString('en-US', { minimumFractionDigits: 2, maximumFractionDigits: 2 });
  return `${value > 0 ? '+' : ''}${rounded}%`;
}

function usableAsset(asset) {
  return asset && known.get(asset.id) === asset.symbol && asset.name &&
    typeof asset.priceUsd === 'number' && Number.isFinite(asset.priceUsd) && asset.priceUsd > 0;
}

function addLine(parent, className, text) {
  const line = document.createElement('p');
  line.className = className;
  line.textContent = text;
  parent.append(line);
}

function renderAssets(assets) {
  list.replaceChildren();
  for (const asset of assets) {
    if (!usableAsset(asset)) continue;
    const item = document.createElement('li');
    item.className = 'reference-price-card' + (asset.id === 'solana' ? ' is-stake' : '');
    addLine(item, 'reference-price-symbol', asset.id === 'solana' ? `${asset.symbol} · stake asset` : `${asset.symbol} · ${asset.name}`);
    addLine(item, 'reference-price-value', formatUsd(asset.priceUsd));
    if (typeof asset.change24hPercent === 'number' && Number.isFinite(asset.change24hPercent)) {
      const change = document.createElement('p');
      change.className = 'reference-change' + (asset.change24hPercent < 0 ? ' down' : ' up');
      change.textContent = `${formatChange(asset.change24hPercent)} 24h`;
      item.append(change);
    } else if (asset.change24hPercent === null) {
      addLine(item, 'reference-change', '24h change unavailable');
    }
    const context = [];
    if (Number.isInteger(asset.marketCapRank) && asset.marketCapRank >= 1) context.push(`Rank ${asset.marketCapRank}`);
    if (typeof asset.marketCapUsd === 'number' && Number.isFinite(asset.marketCapUsd)) context.push(`Mkt cap ${formatCompact(asset.marketCapUsd)}`);
    if (typeof asset.volume24hUsd === 'number' && Number.isFinite(asset.volume24hUsd)) context.push(`24h vol ${formatCompact(asset.volume24hUsd)}`);
    if (context.length) addLine(item, 'reference-context', context.join(' · '));
    list.append(item);
  }
}

function showStatus(text) {
  status.textContent = text;
}

async function refresh(signal) {
  try {
    const response = await fetch(path, { headers: { Accept: 'application/json' }, signal });
    const body = await response.json();
    if (signal.aborted) return;
    if (body?.format !== format || body.source !== 'coingecko' || !Array.isArray(body.assets)) {
      list.replaceChildren();
      showStatus('CoinGecko reference prices are unavailable.');
      return;
    }
    const assets = body.assets.filter(usableAsset);
    if (!assets.length || body.status === 'unavailable') {
      list.replaceChildren();
      showStatus(body.reason === 'rate_limited'
        ? 'CoinGecko rate limit reached. Reference prices stay hidden until the next successful response.'
        : 'CoinGecko reference prices are unavailable.');
      return;
    }
    renderAssets(assets);
    const when = typeof body.observedAt === 'string' ? body.observedAt : '';
    if (body.status === 'stale') {
      showStatus(body.reason === 'rate_limited'
        ? `Last CoinGecko update${when ? ` at ${when}` : ''}. A newer request was rate-limited.`
        : `Last CoinGecko update${when ? ` at ${when}` : ''}. A newer request did not succeed.`);
      return;
    }
    showStatus(when ? `Live CoinGecko prices at ${when}.` : 'Live CoinGecko prices.');
  } catch {
    if (signal.aborted) return;
    list.replaceChildren();
    showStatus('CoinGecko reference prices are unavailable.');
  }
}

if (root && list && status) {
  let controller = new AbortController();
  const run = () => {
    controller.abort();
    controller = new AbortController();
    void refresh(controller.signal);
  };
  run();
  setInterval(run, 60_000);
  document.addEventListener('visibilitychange', () => {
    if (document.visibilityState === 'visible') run();
  });
}
