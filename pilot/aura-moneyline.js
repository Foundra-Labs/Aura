import { validSourcePin } from './market-source-pin.js';

const scale = 10000n;
const maximum = (1n << 64n) - 1n;
const originalLineKinds = new Set(['indication', 'last-trade']);
const validBps = value => Number.isInteger(value) && value > 0 && value < Number(scale);
const validTime = value => typeof value === 'string' && Number.isFinite(Date.parse(value)) &&
  new Date(value).toISOString() === value;
const rounded = (numerator, denominator) => (numerator + denominator / 2n) / denominator;

export function splitMoneyline(pot, yesBps) {
  if (typeof pot !== 'bigint' || pot < 2n || pot > maximum || !validBps(yesBps)) return null;
  const yes = rounded(pot * BigInt(yesBps), scale);
  return yes > 0n && yes < pot ? { yes, no: pot - yes } : null;
}

export function americanOdds(stake, profit) {
  if (stake <= 0n || profit <= 0n) throw new Error('Both stakes must be positive.');
  return stake <= profit ? '+' + rounded(profit * 100n, stake) : '-' + rounded(stake * 100n, profit);
}

export function wagerPricing(marketSource, line, yes, no) {
  if (yes <= 0n || no <= 0n || yes + no > maximum) throw new Error('Enter two positive stakes within the supported total.');
  if (!marketSource) return { version: 1, mode: 'custom' };
  if (!validSourcePin(marketSource) || !originalLineKinds.has(line?.kind) ||
      !validBps(line.yesBps) || !validTime(line.observedAt)) throw new Error('The signed offer does not contain a valid original quote.');
  const published = splitMoneyline(yes + no, line.yesBps);
  return { version: 1, mode: published?.yes === yes ? 'published' : 'override', line };
}

export function readWagerPricing(document, yes, no) {
  let terms;
  try { terms = JSON.parse(document); } catch { return undefined; }
  const pricing = terms?.pricing;
  if (pricing === undefined) return undefined;
  const expected = wagerPricing(terms.marketSource, pricing?.line, yes, no);
  if (pricing?.version !== expected.version || pricing.mode !== expected.mode ||
      (expected.mode === 'custom' && (pricing.line !== undefined || terms.marketSource !== undefined))) {
    throw new Error('The signed pricing description does not match these stakes.');
  }
  return expected;
}
