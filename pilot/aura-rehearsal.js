import { findAuraReportQuorum, hashAuraDocument } from './aura-proof-market-codec.mjs';

export const SHARE_PAYOUT = 1000;
export const STARTING_BALANCE = 250000;

const rehearsalMarkets = [
  {
    id: 'block-activity', name: 'Block activity',
    question: 'Will the next finalized block carry 20 or more transactions?',
    rule: 'Yes if the first finalized block in the observation window contains at least 20 transactions.',
    metric: 'transactions', threshold: 20, observation: 27, split: false,
    history: [468, 482, 477, 505, 500, 535, 523, 558, 551, 581, 572, 607, 595, 622, 610, 630],
  },
  {
    id: 'block-burst', name: 'Block burst',
    question: 'Will a single finalized block carry 50 or more transactions?',
    rule: 'Yes if the first finalized block in the observation window contains at least 50 transactions.',
    metric: 'transactions', threshold: 50, observation: 42, split: false,
    history: [678, 654, 661, 619, 628, 582, 597, 561, 544, 556, 527, 500, 513, 486, 498, 470],
  },
  {
    id: 'publisher-dispute', name: 'Publisher dispute',
    question: 'Will the first finalized block carry 30 or more transactions?',
    rule: 'Yes at 30 or more transactions. Matching verdicts over different evidence hashes do not form a quorum.',
    metric: 'transactions', threshold: 30, observation: 34, split: true,
    history: [449, 467, 445, 491, 515, 507, 514, 487, 528, 512, 537, 498, 491, 518, 504, 510],
  },
];

function book(price) {
  return [18, 31, 58].map((available, index) => ({ price: price + index * 16, available }));
}

export function createRehearsal() {
  const markets = new Map(rehearsalMarkets.map(market => {
    const yes = market.history.at(-1);
    return [market.id, {
      ...market, history: [...market.history], revision: 0, stage: 'open',
      books: { yes: book(yes), no: book(SHARE_PAYOUT - yes + 10) },
      reports: [], activity: [],
    }];
  }));
  return { markets, balance: STARTING_BALANCE, fills: [] };
}

export function bestOffer(market, side) {
  return market.books[side].find(level => level.available > 0)?.price;
}

export function quoteOrder(state, marketId, side, quantity) {
  const market = state.markets.get(marketId);
  if (!market || market.stage !== 'open') throw new Error('This market is closed to new orders.');
  if (side !== 'yes' && side !== 'no') throw new Error('Choose a side.');
  if (!Number.isSafeInteger(quantity) || quantity < 1) throw new Error('Enter a whole number of shares.');

  let remaining = quantity;
  const levels = [];
  for (const level of market.books[side]) {
    const size = Math.min(remaining, level.available);
    if (size > 0) levels.push({ price: level.price, quantity: size });
    remaining -= size;
    if (remaining === 0) break;
  }
  if (remaining) throw new Error(`Only ${quantity - remaining} shares are offered on this side.`);
  const cost = levels.reduce((sum, level) => sum + level.quantity * level.price, 0);
  if (cost > state.balance) throw new Error('Your paper balance cannot cover this order.');
  return { marketId, side, quantity, cost, payout: quantity * SHARE_PAYOUT,
    revision: market.revision, levels };
}

export function fillOrder(state, quoted) {
  const order = quoteOrder(state, quoted.marketId, quoted.side, quoted.quantity);
  if (order.revision !== quoted.revision || order.cost !== quoted.cost) {
    throw new Error('The order book moved. Review the updated quote.');
  }
  const market = state.markets.get(order.marketId);
  for (const fill of order.levels) {
    market.books[order.side].find(level => level.price === fill.price).available -= fill.quantity;
  }
  state.balance -= order.cost;
  market.revision += 1;
  const nextOffer = bestOffer(market, 'yes');
  if (nextOffer !== undefined && nextOffer !== market.history.at(-1)) {
    market.history.push(nextOffer);
    market.history = market.history.slice(-32);
  }
  const fill = { ...order, status: 'open', credit: 0 };
  state.fills.push(fill);
  market.activity.unshift({ title: `${order.side.toUpperCase()} filled`, detail: `${order.quantity} shares · ${order.levels.length} price levels` });
  return fill;
}

export function startRehearsal(market) {
  if (market.stage !== 'open') return false;
  market.stage = 'observing';
  market.activity.unshift({ title: 'Trading closed', detail: 'Reading the rehearsal observation.' });
  return true;
}

export async function advanceRehearsal(state, market) {
  if (market.stage === 'observing') {
    const evidence = { format: 'aura-rehearsal/v1', market: market.id, metric: market.metric, value: market.observation };
    const outcome = market.observation >= market.threshold ? 'yes' : 'no';
    const agreedHash = await hashAuraDocument(JSON.stringify(evidence));
    const reports = await Promise.all(['Publisher A', 'Publisher B', 'Publisher C'].map(async publisher => ({
      publisher, outcome, evidenceHash: market.split
        ? await hashAuraDocument(JSON.stringify({ ...evidence, publisher }))
        : agreedHash,
    })));
    if (market.stage !== 'observing') return;
    market.evidence = evidence;
    market.reports = reports;
    market.stage = 'reporting';
    market.activity.unshift({ title: 'Reports received', detail: `${market.observation} ${market.metric} observed. Comparing verdicts and hashes.` });
    return;
  }
  if (market.stage !== 'reporting') return;
  const outcome = findAuraReportQuorum(market.reports)?.outcome;
  let credit = 0;
  for (const fill of state.fills.filter(item => item.marketId === market.id && item.status === 'open')) {
    fill.status = !outcome ? 'refunded' : fill.side === outcome ? 'won' : 'lost';
    fill.credit = !outcome ? fill.cost : fill.side === outcome ? fill.payout : 0;
    credit += fill.credit;
  }
  state.balance += credit;
  market.outcome = outcome ?? 'refund';
  market.stage = 'settled';
  market.activity.unshift(outcome
    ? { title: `${outcome.toUpperCase()} settled`, detail: `Matching verdict and digest credited ${credit.toLocaleString('en-US')} paper lamports.` }
    : { title: 'No quorum · refunded', detail: 'The evidence hashes differed. Filled orders were refunded at their entry cost.' });
}
