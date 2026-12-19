// SPDX-License-Identifier: MIT
// Copyright (c) 2026 Foundra Labs LLC
import assert from 'node:assert/strict';
import {readFileSync} from 'node:fs';
import {evaluate} from '../proof/five/grid.mjs';
import {evaluateReserves} from './reserve.mjs';
const read = name => JSON.parse(readFileSync(new URL('../proof/five/' + name + '.json', import.meta.url)));
const bank = read('bank'), grid = read('grid'), reserve = read('reserve');

const tie = [6,6,6,3,3,2,3,2,2];
assert.deepEqual(evaluate(tie), {prior:0, compatible:[6], result:0});
assert.equal(evaluateReserves(tie,[0,0,0]).result, 6);
const vetoes = {2:0,3:0,6:0};
for (let n = 0; n < 4 ** 9; n++) {
  const rows = Array.from({length:9}, (_,i) => [0,2,3,6][(n >> (2*i)) & 3]);
  const {compatible, result} = evaluate(rows);
  if (compatible.length === 1 && !result) vetoes[compatible[0]]++;
}
assert.deepEqual(vetoes, {2:54,3:54,6:54});
assert.equal(grid.v11.pendingReasons.uniqueButVetoed, 162);
assert.equal(grid.underV11Coverage.v11WrongWorlds, 0);
assert.equal(grid.v11.compatibleWorlds, 591360);
assert.equal(grid.v11.decisions.pending, 218455);
console.log('Nine seats: 162 unique outcomes vetoed, including 54 ties.');

const current = bank.results['shared-source'], prior = bank.controls['shared-source'];
assert.deepEqual(prior.votes, [3,3,2,2,3,3,3,2,0]);
assert.deepEqual(prior.votes, current.votes);
assert.deepEqual(current.world, [3,1]);
assert.equal(prior.decision, 'no');
assert.equal(prior.agreesWithWorld, false);
assert.deepEqual(prior.end, [650240,1050240,6664960]);
assert.equal(current.decision, 'pending');
assert.deepEqual(current.start, current.end);
assert.deepEqual(current.end, [0,0,8365440]);
assert.equal(bank.results.mixed.decision, 'yes');
assert.deepEqual(bank.results.mixed.end,[1050240,650240,6664960]);
assert.deepEqual(bank.results['outside-model'].votes,[3,3,2,3,3,2,3,3,2]);
assert.equal(bank.results['outside-model'].agreesWithWorld, false);
assert.equal(bank.results['outside-model'].decision, 'no');
assert.deepEqual(bank.results['outside-model'].end, [650240,1050240,6664960]);
console.log('Recorded bank results match the held, paid and outside-model examples.');

const at11 = reserve.byReports[11], at12 = reserve.byReports[12];
assert.equal(at11.targetDecisions, 72576);
assert.equal(at11.targetWorlds, at11.targetDecisions);
assert.equal(at11.coveredWorlds - at11.decisions, 216);
assert.equal(at12.coveredWorlds, 106515);
assert.equal(at12.coveredWorlds, at12.decisions);
assert.equal(reserve.totals.wrongDecisions, 0);
console.log('Reserve model: 216 covered worlds still pending at 11, none at 12.');
