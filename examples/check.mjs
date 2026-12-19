// SPDX-License-Identifier: MIT
// Copyright (c) 2026 Foundra Labs LLC
import assert from 'node:assert/strict';
import { readFileSync } from 'node:fs';
import { evaluateReserves } from './reserve.mjs';

const empty = Array(9).fill(0);
assert.throws(() => evaluateReserves([], []), RangeError);
assert.throws(() => evaluateReserves(new Array(9), []), TypeError);
assert.throws(() => evaluateReserves(empty, [1]), TypeError);
assert.throws(() => evaluateReserves(empty, ['2']), TypeError);
assert.throws(() => evaluateReserves(empty), TypeError);
assert.deepEqual(evaluateReserves(empty, []), { compatible: [2, 3, 6], result: 0 });
assert.equal(evaluateReserves(empty, Array(6).fill(6)).result, 6);
assert.equal(evaluateReserves(empty, Array(5).fill(2)).result, 0);

// Independent comparison. Allow every selection of five seats, every
// pair of primary groups, and all their subsets. No score thresholds are
// used in the reference lookup at decision time.
const expected = JSON.parse(readFileSync(new URL('../proof/five/reserve.json', import.meta.url)));
const allowed = new Uint8Array(4096);
let masks = 0;
function enable(mask) {
  masks++;
  for (let subset = mask; subset !== 0; subset = (subset - 1) & mask) allowed[subset] = 1;
  allowed[0] = 1;
}
function subsets(start, left, mask) {
  if (left === 0) return enable(mask);
  for (let i = start; i <= 12 - left; ++i) subsets(i + 1, left - 1, mask | (1 << i));
}
subsets(0, 5, 0);
for (const pair of [0o077, 0o707, 0o770]) enable(pair);
assert.equal(masks, expected.failureMasks);

const code = [0, 2, 3, 6];
const primary = Array(9).fill(0), reserves = Array(3).fill(0);
let views = 0, covered = 0, unique = 0;
function check(i, yes, no, tie) {
  if (i < 12) {
    const bit = 1 << i;
    for (const item of code) {
      if (i < 9) primary[i] = item;
      else reserves[i - 9] = item;
      check(i + 1, item === 2 ? yes | bit : yes, item === 3 ? no | bit : no, item === 6 ? tie | bit : tie);
    }
    return;
  }
  const {compatible, result} = evaluateReserves(primary, reserves);
  const a = allowed[no | tie], b = allowed[yes | tie], c = allowed[yes | no];
  const size = a + b + c;
  const single = size === 1 ? (a ? 2 : b ? 3 : 6) : 0;
  if (compatible.length !== size || Number(compatible.includes(2)) !== a ||
      Number(compatible.includes(3)) !== b || Number(compatible.includes(6)) !== c ||
      result !== single) throw new Error(JSON.stringify({primary, reserves, compatible, result}));
  views++;
  covered += size;
  if (single) unique++;
}
check(0, 0, 0, 0);
assert.equal(views, expected.totals.views);
assert.equal(covered, expected.totals.coveredWorlds);
assert.equal(unique, expected.totals.decisions);
console.log('Reserve example matched all', views, 'views and', covered, 'covered worlds.');
