import {
  advanceRehearsal, bestOffer, createRehearsal, fillOrder, quoteOrder, SHARE_PAYOUT, startRehearsal,
} from './aura-rehearsal.js';

const get = id => document.getElementById('terminal-' + id);
const count = new Intl.NumberFormat('en-US');
const state = createRehearsal();
const phases = { open: 'Open', observing: 'Observing', reporting: 'Checking quorum', settled: 'Settled' };
const plot = get('history');
const canvas = plot.querySelector('canvas');
const percent = price => price === undefined ? '—' : (price / SHARE_PAYOUT * 100).toFixed(1) + '%';
const money = value => count.format(value) + ' L';
const hashText = bytes => [...bytes].map(byte => byte.toString(16).padStart(2, '0')).join('');
const wait = ms => new Promise(resolve => setTimeout(resolve, ms));

let selected = state.markets.values().next().value;
let side = 'yes';
let quote;

function node(tag, text, className) {
  const element = document.createElement(tag);
  element.textContent = text;
  if (className) element.className = className;
  return element;
}

function announce(message, error = false) {
  get('message').textContent = message;
  get('message').dataset.error = error;
}

const selectors = Array.from(state.markets.values(), market => {
  const button = node('button', '');
  button.type = 'button';
  button.append(node('strong', market.name), node('span', ''));
  button.addEventListener('click', () => {
    selected = market;
    render();
  });
  return { button, market };
});
get('selector').append(...selectors.map(({ button }) => button));

function drawHistory() {
  const history = selected.history;
  plot.setAttribute('aria-label', `Paper YES price history from ${percent(history[0])} to ${percent(history.at(-1))}.`);
  const { width, height } = plot.getBoundingClientRect();
  if (width < 70 || height < 20) return;
  const scale = window.devicePixelRatio || 1;
  canvas.width = Math.round(width * scale);
  canvas.height = Math.round(height * scale);
  const ctx = canvas.getContext('2d');
  if (!ctx) return;
  ctx.scale(scale, scale);
  const min = Math.max(0, Math.floor((Math.min(...history) - 28) / 50) * 50);
  const max = Math.min(SHARE_PAYOUT, Math.ceil((Math.max(...history) + 28) / 50) * 50);
  const left = 5;
  const right = width - 52;
  const bottom = height - 14;
  const top = 12;
  const x = index => left + (right - left) * index / (history.length - 1);
  const y = price => bottom - (bottom - top) * (price - min) / (max - min);

  ctx.font = '12px ui-monospace, monospace';
  ctx.textBaseline = 'middle';
  for (const price of [min, (max + min) / 2, max]) {
    const line = y(price);
    ctx.strokeStyle = '#e5ddec';
    ctx.beginPath();
    ctx.moveTo(left, line);
    ctx.lineTo(right, line);
    ctx.stroke();
    ctx.fillStyle = '#62576d';
    ctx.fillText(percent(price), right + 6, line);
  }

  function trace() {
    ctx.beginPath();
    ctx.moveTo(left, y(history[0]));
    history.slice(1).forEach((price, index) => ctx.lineTo(x(index + 1), y(price)));
  }
  trace();
  ctx.lineTo(right, bottom);
  ctx.lineTo(left, bottom);
  ctx.closePath();
  const fill = ctx.createLinearGradient(0, top, 0, bottom);
  fill.addColorStop(0, '#8465e44b');
  fill.addColorStop(1, '#8465e409');
  ctx.fillStyle = fill;
  ctx.fill();
  trace();
  ctx.lineWidth = 2;
  ctx.lineJoin = 'round';
  ctx.strokeStyle = '#5938ca';
  ctx.stroke();
  ctx.beginPath();
  ctx.arc(right, y(history.at(-1)), 3.5, 0, Math.PI * 2);
  ctx.fillStyle = '#5938ca';
  ctx.fill();
}

function renderBook() {
  get('book').replaceChildren(...['yes', 'no'].flatMap(label => selected.books[label].map(({ price, available }) => {
    const row = node('tr', '');
    row.dataset.side = label;
    const size = node('td', '');
    const meter = node('meter', '', 'terminal-depth');
    meter.max = 58;
    meter.value = available;
    meter.setAttribute('aria-hidden', 'true');
    size.append(meter, node('span', String(available)));
    row.append(node('td', label.toUpperCase()), node('td', percent(price)), size);
    return row;
  })));
}

const sideButtons = [...document.querySelectorAll('[data-terminal-side]')];

function renderQuote() {
  const open = selected.stage === 'open';
  for (const button of sideButtons) {
    button.setAttribute('aria-pressed', button.dataset.terminalSide === side);
    button.disabled = !open;
  }
  get('quantity').disabled = !open;
  quote = undefined;
  if (open) {
    try {
      quote = quoteOrder(state, selected.id, side, get('quantity').valueAsNumber);
      const levels = quote.levels.length;
      announce(levels > 1 ? `Sweeps ${levels} price levels.` : '');
    } catch (error) {
      announce(error.message, true);
    }
  } else announce('This market is closed to new orders.');
  get('order-button').disabled = !quote;
  get('order-button').textContent = `Buy ${side.toUpperCase()} shares`;
  get('entry').textContent = quote ? percent(quote.cost / quote.quantity) : '—';
  get('cost').textContent = quote ? money(quote.cost) : '—';
  get('payout').textContent = quote ? money(quote.payout) : '—';
}

function renderPositions() {
  get('balance').textContent = count.format(state.balance);
  get('open-count').textContent = state.fills.filter(fill => fill.status === 'open').length;
  get('positions-empty').hidden = state.fills.length > 0;
  get('position-table').hidden = state.fills.length === 0;
  get('positions').replaceChildren(...state.fills.toReversed().map(fill => {
    const row = node('tr', '');
    const positionSide = node('td', fill.side.toUpperCase());
    positionSide.dataset.side = fill.side;
    row.append(node('td', state.markets.get(fill.marketId).name), positionSide, node('td', String(fill.quantity)),
      node('td', money(fill.cost)), node('td', fill.status === 'open' ? '—' : money(fill.credit)), node('td', fill.status));
    return row;
  }));
}

function renderSettlement() {
  const stages = {
    open: 'Close the paper book, collect reports, and apply the quorum rule.',
    observing: 'Waiting for the simulated observation.',
    reporting: 'Comparing publisher verdicts and evidence digests.',
    settled: selected.outcome === 'refund' ? 'No quorum. Filled orders were refunded.' : `${selected.outcome?.toUpperCase()} won. Payouts are reflected in the paper balance.`,
  };
  get('settlement-note').textContent = stages[selected.stage];
  get('resolution').disabled = selected.stage !== 'open';
  get('resolution').textContent = selected.stage === 'open' ? 'Run settlement' : phases[selected.stage];
  get('events').replaceChildren(...selected.activity.map(event => {
    const item = node('li', '');
    item.append(node('strong', event.title), node('span', event.detail));
    return item;
  }));
  get('evidence').hidden = selected.reports.length === 0;
  get('observation').textContent = selected.evidence ? JSON.stringify(selected.evidence, null, 2) : '';
  get('reports').replaceChildren(...selected.reports.map(report => {
    const item = node('div', '');
    item.append(node('dt', `${report.publisher} · ${report.outcome.toUpperCase()}`), node('dd', hashText(report.evidenceHash)));
    return item;
  }));
}

function render() {
  for (const { button, market } of selectors) {
    button.setAttribute('aria-pressed', selected === market);
    button.lastElementChild.textContent = market.stage === 'open' ? percent(bestOffer(market, 'yes')) : phases[market.stage];
  }
  get('market-title').textContent = selected.name;
  get('phase').textContent = phases[selected.stage];
  get('phase').dataset.stage = selected.stage;
  get('question').textContent = selected.question;
  get('rule').textContent = selected.rule;
  get('price').textContent = selected.stage === 'open' ? percent(bestOffer(selected, 'yes')) : '—';
  renderBook();
  renderQuote();
  renderPositions();
  renderSettlement();
  drawHistory();
}

for (const button of sideButtons) button.addEventListener('click', () => {
  side = button.dataset.terminalSide;
  renderQuote();
});
get('quantity').addEventListener('input', renderQuote);
get('order').addEventListener('submit', event => {
  event.preventDefault();
  if (!quote) return;
  try {
    const fill = fillOrder(state, quote);
    render();
    announce(`Filled ${fill.quantity} ${fill.side.toUpperCase()} shares.`);
  } catch (error) {
    renderQuote();
    announce(error.message, true);
  }
});

get('resolution').addEventListener('click', async () => {
  const market = selected;
  if (!startRehearsal(market)) return;
  render();
  try {
    await wait(700);
    await advanceRehearsal(state, market);
    render();
    await wait(700);
    await advanceRehearsal(state, market);
    render();
  } catch {
    market.stage = 'open';
    market.activity.unshift({ title: 'Settlement interrupted', detail: 'The browser could not compute the evidence hashes. Run settlement again.' });
    render();
  }
});

new ResizeObserver(drawHistory).observe(plot);
render();
