import { sourceNames, validSourcePin } from './market-source-pin.js';
import { americanOdds, publishedLine } from './aura-moneyline.js';

const el = id => document.getElementById('feed-' + id);
const buttons = [...document.querySelectorAll('[data-feed-source]')];
const date = new Intl.DateTimeFormat('en-US', { timeZone: 'UTC', month: 'short', day: 'numeric', year: 'numeric' });
const time = new Intl.DateTimeFormat('en-US', { timeZone: 'UTC', hour: '2-digit', minute: '2-digit', hourCycle: 'h23' });
const number = new Intl.NumberFormat('en-US', { maximumFractionDigits: 2 });
const percentage = price => number.format(price / 100) + '%';
const pageSize = 6;
let selected = 'all';
let snapshots = [];
let pending = false;
let shown = pageSize;

function node(tag, text = '', className) {
  const element = document.createElement(tag);
  element.textContent = text;
  if (className) element.className = className;
  return element;
}

function displayPrice(label, price) {
  const stake = BigInt(price);
  const other = 10000n - stake;
  const item = node('div', '', 'venue-price');
  item.append(node('span', label), node('strong', percentage(price)), node('small', americanOdds(stake, other)));
  return item;
}

function marketCard(market, snapshot) {
  const card = node('article', '', 'venue-card');
  card.dataset.source = market.source;
  const key = market.source + ':' + market.id;
  const meta = node('div', '', 'venue-meta');
  const link = node('a', 'Source', 'venue-link');
  link.href = market.marketPage;
  link.target = '_blank';
  link.rel = 'noopener noreferrer';
  link.dataset.feedFocus = key + ':source';
  link.setAttribute('aria-label', 'View source for ' + market.title);
  meta.append(node('span', sourceNames[market.source], 'venue-chip'), link);
  card.append(meta, node('h3', market.title));

  const line = publishedLine(market.source, market.quote, snapshot.observedAt);
  if (line) {
    const quotes = node('div', '', 'venue-prices');
    quotes.setAttribute('aria-label', 'Published Yes price and implied No price');
    quotes.append(displayPrice('Yes', line.yesBps), displayPrice('No', 10000 - line.yesBps));
    card.append(quotes);
  } else {
    card.append(node('p', 'Awaiting a published moneyline', 'venue-awaiting'));
  }
  const footer = node('div', '', 'venue-footer');
  const footnote = node('div', '', 'venue-footnote');
  if (line) footnote.append(node('div', line.kind === 'last-trade' ? 'Yes last trade · No implied' : 'Yes indication · No implied'));
  if (market.quote?.kind === 'book' && [market.quote.yesBidBps, market.quote.yesAskBps].every(Number.isInteger)) {
    footnote.append(node('div', `Yes bid / ask ${percentage(market.quote.yesBidBps)} / ${percentage(market.quote.yesAskBps)}`));
  }
  if (Number.isFinite(Date.parse(market.closesAt))) footnote.append(node('div', 'Closes ' + date.format(new Date(market.closesAt))));
  const button = node('button', 'Draft wager', 'button quiet');
  button.type = 'button';
  button.dataset.feedFocus = key + ':draft';
  button.disabled = snapshot.status !== 'fresh' || !line;
  button.setAttribute('aria-label', 'Draft wager for ' + market.title);
  button.addEventListener('click', () => window.dispatchEvent(new CustomEvent('aura-market-source', {
    detail: { ...market, observedAt: snapshot.observedAt },
  })));
  footer.append(footnote, button);
  card.append(footer);
  return card;
}

function visibleMarkets(active) {
  const rows = active.map(snapshot => snapshot.markets.flatMap(market => {
    if (market.source !== snapshot.source || !validSourcePin({ version: 1, ...market })) return [];
    return [[market, snapshot]];
  }));
  const mixed = Array.from({ length: Math.max(0, ...rows.map(row => row.length)) }, (_, index) => rows.flatMap(row => row[index] ? [row[index]] : [])).flat();
  const query = el('search').value.trim().toLocaleLowerCase();
  return mixed.filter(([market]) => !query || `${market.title} ${market.id}`.toLocaleLowerCase().includes(query));
}

function render() {
  const focus = document.activeElement?.dataset.feedFocus;
  const active = snapshots.filter(provider => selected === 'all' || provider.source === selected);
  const markets = visibleMarkets(active);
  const fresh = active.filter(provider => provider.status === 'fresh');
  const paused = active.length > 0 && active.every(provider => provider.status === 'disabled');
  const status = paused ? 'disabled' : active.length && fresh.length === active.length ? 'fresh' :
    fresh.length || active.some(p => p.status === 'stale') ? 'stale' : 'unavailable';
  for (const button of buttons) button.setAttribute('aria-pressed', button.dataset.feedSource === selected);
  el('status').dataset.status = status;
  el('status').textContent = fresh.length
    ? fresh.map(provider => sourceNames[provider.source] + ' ' + time.format(new Date(provider.observedAt))).join(' · ') + ' UTC' + (status === 'stale' ? ' · Some quotes unavailable' : '')
    : status === 'stale' ? 'Last available quotes · Drafting paused' : paused ? 'Venue feeds paused' : 'Venue quotes temporarily unavailable';
  el('markets').replaceChildren(...markets.slice(0, shown).map(([market, snapshot]) => marketCard(market, snapshot)));
  el('empty').hidden = markets.length > 0;
  el('empty').textContent = paused ? 'You can draft a test wager with Solana evidence or your own terms.' :
    el('search').value.trim() ? 'No markets match this search.' : 'No open markets in this venue snapshot.';
  el('count').textContent = markets.length ? `Showing ${Math.min(shown, markets.length)} of ${markets.length} markets` : '';
  el('more').hidden = shown >= markets.length;
  if (focus) [...el('markets').querySelectorAll('[data-feed-focus]')]
    .find(item => item.dataset.feedFocus === focus)?.focus({ preventScroll: true });
}

async function refresh() {
  if (pending) return;
  pending = true;
  el('refresh').disabled = true;
  try {
    const response = await fetch('/api/market-feeds', { signal: AbortSignal.timeout(9000) });
    if (!response.ok) throw new Error('Feed unavailable.');
    const result = await response.json();
    if (result.format !== 'foundra-aura/market-feeds/v1' || !Array.isArray(result.providers)) throw new Error('Unsupported feed.');
    snapshots = result.providers.filter(snapshot => Object.hasOwn(sourceNames, snapshot.source) && Array.isArray(snapshot.markets));
  } catch {
    snapshots = snapshots.filter(snapshot => Date.now() - Date.parse(snapshot.observedAt) <= 5 * 60_000)
      .map(snapshot => ({ ...snapshot, status: 'stale' }));
  } finally {
    pending = false;
    el('refresh').disabled = false;
    render();
  }
}

for (const button of buttons) button.addEventListener('click', () => {
  selected = button.dataset.feedSource;
  shown = pageSize;
  render();
});
el('search').addEventListener('input', () => { shown = pageSize; render(); });
el('more').addEventListener('click', () => {
  const previous = shown;
  shown += pageSize;
  render();
  el('markets').children[previous]?.querySelector('a')?.focus({ preventScroll: true });
});
el('refresh').addEventListener('click', refresh);
void refresh();
setInterval(() => { if (!document.hidden) void refresh(); }, 30_000);
document.addEventListener('visibilitychange', () => { if (!document.hidden) void refresh(); });
