import assert from 'node:assert/strict';
import { readFileSync } from 'node:fs';
import { findAuraReportQuorum } from '../aura-proof-market-codec.mjs';
import {
  advanceRehearsal, createRehearsal, fillOrder, quoteOrder, STARTING_BALANCE, startRehearsal,
} from '../build/direct-site/markets/aura-rehearsal.js';

const vectors = readFileSync(new URL('../build/aura-rehearsal-vectors.txt', import.meta.url), 'utf8').trim().split('\n');
const expectations = new Map();
const books = createRehearsal();
let quotes = 0;
for (const line of vectors) {
  const [check, market, side, quantity, result] = line.split(' ');
  if (check === 'credit') {
    expectations.set(`${market}:${side}:${quantity}`, Number(result));
    continue;
  }
  assert.equal(check, 'quote');
  if (result === 'rejected') assert.throws(() => quoteOrder(books, market, side, Number(quantity)));
  else assert.equal(quoteOrder(books, market, side, Number(quantity)).cost, Number(result));
  quotes += 1;
}
assert.equal(quotes, 660);

const outcomes = new Map([['block-activity', 'yes'], ['block-burst', 'no'], ['publisher-dispute', 'refund']]);
for (const [id, outcome] of outcomes) {
  const state = createRehearsal();
  const market = state.markets.get(id);
  const yes = fillOrder(state, quoteOrder(state, id, 'yes', 10));
  const no = fillOrder(state, quoteOrder(state, id, 'no', 10));
  assert.equal(state.balance, STARTING_BALANCE - yes.cost - no.cost);
  assert.equal(startRehearsal(market), true);
  assert.equal(startRehearsal(market), false);
  assert.throws(() => quoteOrder(state, id, 'yes', 1), /closed/);
  await Promise.all([advanceRehearsal(state, market), advanceRehearsal(state, market)]);
  assert.equal(market.stage, 'reporting');
  await advanceRehearsal(state, market);
  assert.equal(market.stage, 'settled');
  assert.equal(market.outcome, outcome);
  assert.equal(yes.credit, expectations.get(`${id}:${outcome}:yes`));
  assert.equal(no.credit, expectations.get(`${id}:${outcome}:no`));
  assert.equal(state.balance, STARTING_BALANCE - yes.cost - no.cost + yes.credit + no.credit);
  const settled = state.balance;
  await advanceRehearsal(state, market);
  assert.equal(state.balance, settled, 'A completed replay cannot credit twice.');
  assert.equal(market.activity.filter(event => event.title === 'Reports received').length, 1);
  assert.equal(findAuraReportQuorum([market.reports[0], market.reports[0]]), undefined);
}

const orderBook = createRehearsal();
const offer = quoteOrder(orderBook, 'block-activity', 'yes', 20);
assert.deepEqual(offer.levels, [{ price: 630, quantity: 18 }, { price: 646, quantity: 2 }]);
const stale = quoteOrder(orderBook, 'block-activity', 'yes', 10);
fillOrder(orderBook, offer);
assert.throws(() => fillOrder(orderBook, stale), /book moved/);
assert.equal(quoteOrder(orderBook, 'block-activity', 'yes', 10).cost, 6460);
const oldBalance = orderBook.balance;
orderBook.balance = 1;
assert.throws(() => quoteOrder(orderBook, 'block-activity', 'yes', 1), /balance/);
assert.equal(orderBook.balance, 1);
assert.ok(oldBalance > 1);
console.log(`${quotes} Lean quote vectors matched. Both winners, exact refunds, stale quotes, and repeated settlement passed.`);
