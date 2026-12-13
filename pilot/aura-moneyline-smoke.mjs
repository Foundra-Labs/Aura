import assert from 'node:assert/strict';
import { readFileSync } from 'node:fs';
import { splitMoneyline, wagerPricing } from './aura-moneyline.js';

const vectors = readFileSync(new URL('../build/aura-moneyline-vectors.txt', import.meta.url), 'utf8').trim().split('\n');
const market = { version: 1, source: 'legacy-source', id: '101', rulesSha256: '01'.repeat(32) };
const observedAt = '2026-12-07T12:00:00.000Z';
let checkedOverrides = 0;
for (const vector of vectors) {
  const [potText, bpsText, yesText, noText] = vector.split(' ');
  const pot = BigInt(potText);
  const yesBps = Number(bpsText);
  const actual = splitMoneyline(pot, yesBps);
  if (yesText === 'rejected') {
    assert.equal(actual, null, vector);
    continue;
  }
  const yes = BigInt(yesText);
  const no = BigInt(noText);
  assert.deepEqual(actual, { yes, no }, vector);
  const quote = { kind: 'indication', yesBps, observedAt };
  assert.equal(wagerPricing(market, quote, yes, no).mode, 'published');
  if (pot > 2n) {
    const delta = no > 1n ? 1n : -1n;
    assert.equal(wagerPricing(market, quote, yes + delta, no - delta).mode, 'override');
    checkedOverrides += 1;
  }
}
assert.equal(vectors.length, 100_010);
assert.ok(checkedOverrides > 40_000);
console.log(`${vectors.length} Lean moneyline vectors and ${checkedOverrides} one-lamport odds overrides matched.`);
