const el = id => document.getElementById('wagers-' + id);
const numbers = new Intl.NumberFormat('en-US');
const amount = value => numbers.format(BigInt(value));
const address = /^[1-9A-HJ-NP-Za-km-z]{32,44}$/;
const integer = /^\d{1,20}$/;
const demoMarket = document.getElementById('foundra-devnet-demo')?.dataset.market;
const payoutLabels = {
  'paid-yes': 'Yes paid', 'paid-no': 'No paid', 'refunded-void': 'Void · refunded',
  'refunded-no-quorum': 'No quorum · refunded',
};

function element(tag, text, className) {
  const item = document.createElement(tag);
  item.textContent = text;
  if (className) item.className = className;
  return item;
}

function status(id, message, state) {
  el(id).textContent = message;
  el(id).dataset.status = state;
}

function recordLink(row, label) {
  const link = element('a', label, 'button quiet');
  link.href = '/markets/?' + new URLSearchParams({ market: row.market }) + '#verify';
  return link;
}

function recordCard(row, funded) {
  const item = element('li', '', 'wager-record');
  const body = element('div', '');
  const stage = funded ? BigInt(row.observedSlot) < BigInt(row.cutoffSlot) ? 'Awaiting observation' :
    BigInt(row.observedSlot) < BigInt(row.reportBySlot) ? 'Reporting open' : 'Ready to close' : payoutLabels[row.state];
  const title = funded ? `Wager ${row.market.slice(0, 6)}…${row.market.slice(-4)}` : row.title || 'Aura devnet settlement';
  const values = funded ? row.stakeLamports : row.payoutLamports;
  const detail = `Yes ${amount(values.yes)} · No ${amount(values.no)} test lamports`;
  body.append(element('span', stage, 'wager-stage'), element('h4', title), element('p', detail),
    element('p', (funded ? 'Reports close at slot ' + amount(row.reportBySlot) : 'Finalized at slot ' + amount(row.settlementSlot))));
  const actions = element('div', '', 'wager-record-actions');
  actions.append(recordLink(row, funded ? 'View wager' : 'Verify record'));
  if (row.proofPath === '/markets/example.json') {
    const proof = element('a', 'Proof bundle');
    proof.href = row.proofPath;
    actions.append(proof);
  }
  item.append(body, actions);
  return item;
}

function validAmounts(values) {
  return integer.test(values?.yes) && integer.test(values?.no);
}

async function feed(path, format, rows) {
  const response = await fetch(path, { signal: AbortSignal.timeout(14_000) });
  if (!response.ok) throw new Error('Feed unavailable.');
  const result = await response.json();
  if (result.format !== format || result.network !== 'solana:devnet' || !Array.isArray(result[rows])) {
    throw new Error('Unexpected feed.');
  }
  return result;
}

let pending = false;
async function refresh() {
  if (pending) return;
  pending = true;
  el('refresh').disabled = true;
  try {
    const [board, example] = await Promise.allSettled([
      feed('/api/aura-wagers', 'foundra-aura/wager-board/v1', 'wagers'),
      feed('/api/aura-feed', 'foundra-aura/verified-market-feed/v1', 'markets'),
    ]);
    const current = board.status === 'fulfilled' && board.value.status === 'fresh';
    const wagers = board.status === 'fulfilled' ? board.value.wagers : [];
    const open = (current ? wagers : []).filter(row => row?.state === 'funded' && address.test(row.market) &&
      [row.observedSlot, row.cutoffSlot, row.reportBySlot].every(value => integer.test(value)) && validAmounts(row.stakeLamports));
    el('open').replaceChildren(...open.map(row => recordCard(row, true)));
    el('open').hidden = !open.length;
    el('empty').hidden = !current || open.length > 0;
    el('count').hidden = !current;
    el('count').textContent = String(open.length);
    status('status', current ? 'Current public board' : 'Current wager status is unavailable. Try refreshing.', current ? 'fresh' : 'unavailable');

    const archived = example.status === 'fulfilled' ? example.value.markets : [];
    const activity = [...new Map([...wagers, ...archived].filter(row => address.test(row?.market) && row.market !== demoMarket &&
      Object.hasOwn(payoutLabels, row.state) && integer.test(row.settlementSlot) && validAmounts(row.payoutLamports))
      .map(row => [row.market, row])).values()].sort((left, right) =>
      Math.sign(Number(BigInt(right.settlementSlot) - BigInt(left.settlementSlot))));
    el('activity').replaceChildren(...activity.slice(0, 6).map(row => recordCard(row, false)));
    el('activity').hidden = !activity.length;
    const freshActivity = (example.status === 'fulfilled' && example.value.status === 'fresh' && archived.length > 0) ||
      (current && wagers.some(row => Object.hasOwn(payoutLabels, row?.state)));
    const activityAvailable = current || example.status === 'fulfilled';
    const emptyActivity = activityAvailable ? 'No additional settlements to show.' : 'Live settlement feed is unavailable. Try refreshing.';
    const recordStatus = freshActivity ? 'Finalized records verified' : 'Previously verified records';
    status('activity-status', activity.length ? recordStatus : emptyActivity, freshActivity ? 'fresh' : 'stale');
  } finally {
    pending = false;
    el('refresh').disabled = false;
  }
}

el('refresh').addEventListener('click', refresh);
void refresh();
setInterval(() => { if (!document.hidden) void refresh(); }, 30_000);
document.addEventListener('visibilitychange', () => { if (!document.hidden) void refresh(); });
