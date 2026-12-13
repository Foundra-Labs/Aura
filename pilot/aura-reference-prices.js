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
    (asset.sourceStatus === 'fresh' || asset.sourceStatus === 'stale') &&
    typeof asset.sourceUpdatedAt === 'string' && Number.isFinite(Date.parse(asset.sourceUpdatedAt)) &&
    typeof asset.priceUsd === 'number' && Number.isFinite(asset.priceUsd) && asset.priceUsd > 0;
}

function displayTime(iso) {
  return new Date(iso).toISOString().slice(0, 19).replace('T', ' ') + ' UTC';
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
    const title = asset.id === 'solana' ? 'SOL · stake asset' : `${asset.symbol} · ${asset.name}`;
    addLine(item, 'reference-price-symbol', asset.sourceStatus === 'stale' ? `${title} · Stale` : title);
    addLine(item, 'reference-price-value', formatUsd(asset.priceUsd));
    addLine(item, 'reference-context', `CoinGecko update ${displayTime(asset.sourceUpdatedAt)}`);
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
    const withheld = Array.isArray(body.withheld) ? body.withheld : [];
    const messages = [];
    if (body.observedAt && Number.isFinite(Date.parse(body.observedAt))) {
      messages.push(`Aura fetched prices at ${displayTime(body.observedAt)}.`);
    }
    if (body.reason === 'rate_limited') messages.push('CoinGecko rate-limited the latest request.');
    else if (body.reason === 'unavailable') messages.push('The latest request failed.');
    for (const asset of withheld) {
      messages.push(asset.reason === 'expired'
        ? `${asset.symbol} hidden because the quote is over 15 minutes old.`
        : `${asset.symbol} hidden because its update time is unknown or invalid.`);
    }
    if (!assets.length || body.status === 'unavailable') {
      list.replaceChildren();
      messages.unshift('CoinGecko reference prices are unavailable.');
    } else {
      renderAssets(assets);
    }
    showStatus(messages.join(' '));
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
