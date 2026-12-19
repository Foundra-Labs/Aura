// Run with node proof/five/grid.mjs. Counts are exhaustive, not probabilities.
// A grid is one ordered set of nine rows. A world is a grid plus a compatible
// true classification, counted once even if several failure sets cover it.
import assert from 'node:assert/strict';
import { pathToFileURL } from 'node:url';

const outcomes = [2, 3, 6];
const alphabet = [0, ...outcomes];
const label = {0: 'pending', 2: 'yes', 3: 'no', 6: 'tie'};

// 0 absent, 2 Yes, 3 No, 6 tie (refund). Zero in the result means wait.
// This executable reference uses the compact predicate from the Lean model.
export function evaluate(rows, version = 11) {
  if (!Array.isArray(rows) || rows.length !== 9 || !Array.from(rows).every(v => alphabet.includes(v)))
    throw new TypeError('Expected nine outcome codes from 0, 2, 3, 6');
  if (![10, 11].includes(version)) throw new RangeError('Expected V10 or V11');
  const qualifying = outcomes.filter(t => rows.filter(v => v === t).length >= 4);
  const prior = qualifying.length === 1 ? qualifying[0] : 0;
  const compatible = outcomes.filter(t =>
    rows.filter(v => v !== 0 && v !== t).length <= (version === 11 ? 5 : 4) ||
    [0, 3, 6].some(i => rows.slice(i, i + 3).every(v => v === 0 || v === t)));
  const result = compatible.length === 1 && compatible[0] === prior ? prior : 0;
  return {prior, compatible, result};
}

// Independent oracle. For each possible set of contradicting seats, find
// whether some allowed failure mask contains it. No mismatch threshold or
// clean-group check is used when deciding the actual candidate set here.
const all = (1 << 9) - 1;
const masks = Array.from({length: all + 1}, (_, i) => i);
const weight = masks.map(mask => mask.toString(2).replaceAll('0', '').length);
function oracle(budget) {
  const faults = masks.filter(mask => weight[mask] === budget);
  assert.equal(faults.length, 126);
  faults.push(0b000111111, 0b111000111, 0b111111000);
  assert.equal(new Set(faults).size, 129);
  const possible = masks.map(wrong => faults.some(fault => (wrong & fault) === wrong));
  const maximal = faults.filter(a => !faults.some(b => a !== b && (a & b) === a));
  return {possible, enumerated: faults.length, maximal: maximal.length};
}

function verify(rows, policy, actual, prior, wrong) {
  const possible = outcomes.filter(t => policy.possible[wrong[t]]);
  assert.equal(actual.prior, prior);
  assert.deepEqual(actual.compatible, possible);
  assert.equal(actual.result, possible.length === 1 && possible.includes(prior) ? prior : 0);
  for (const truth of possible) assert.ok(actual.result === 0 || actual.result === truth);
}

function totals(policy) {
  return {
    enumeratedFaultSets: policy.enumerated, maximalFaultSets: policy.maximal,
    compatibleWorlds: 0, decisions: {pending: 0, yes: 0, no: 0, tie: 0},
    pendingReasons: {ambiguous: 0, inconsistent: 0, uniqueButVetoed: 0},
  };
}

function count(summary, decision) {
  summary.compatibleWorlds += decision.compatible.length;
  summary.decisions[label[decision.result]]++;
  if (decision.result !== 0) return;
  if (decision.compatible.length === 0) summary.pendingReasons.inconsistent++;
  else if (decision.compatible.length > 1) summary.pendingReasons.ambiguous++;
  else summary.pendingReasons.uniqueButVetoed++;
}

function example(rows) {
  return {rows, v10: evaluate(rows, 10), v11: evaluate(rows)};
}

export function exhaustive() {
  const older = oracle(4), newer = oracle(5);
  const grids = 4 ** 9;
  const v10 = totals(older), v11 = totals(newer);
  const changes = {deferred: 0, newlyDecided: 0, sameDecision: 0, bothPending: 0};
  const byMissing = Array.from({length: 10}, (_, missing) =>
    ({missing, grids: 0, v10Pending: 0, v11Pending: 0, deferred: 0, newlyDecided: 0}));
  const covered = {v10WrongGrids: 0, v10WrongWorlds: 0, v11WrongWorlds: 0,
    v10WrongWinner: 0, v10FalseRefund: 0, v10AwardOnTrueTie: 0,
    fiveAcrossGroups: 0, fiveAcrossGroupsDecided: 0, fiveIdenticalFalse: 0,
    fiveIdenticalFalseDecided: 0};
  const examples = {
    v10Failure: example([3,3,2,2,3,3,3,2,0]),
    fullSplit: example([3,3,2,2,3,3,3,2,2]),
    mixedFive: example([2,3,6,2,3,6,2,2,3]),
    twoGroups: example([3,3,3,3,3,3,2,2,2]),
    beforeLate: example([3,2,2,3,2,2,3,2,0]),
    afterLate: example([3,2,2,3,2,2,3,2,2]),
    outsideSix: example([3,3,2,3,3,2,3,3,2]),
  };
  for (let index = 0; index < grids; index++) {
    const rows = [], seats = new Uint16Array(7), wrong = new Uint16Array(7);
    for (let i = 0; i < 9; i++) {
      const code = alphabet[(index >>> (2*i)) & 3];
      rows.push(code);
      seats[code] |= 1 << i;
    }
    for (const t of outcomes) wrong[t] = all ^ seats[0] ^ seats[t];
    const quorums = outcomes.filter(t => weight[seats[t]] >= 4);
    const prior = quorums.length === 1 ? quorums[0] : 0;
    const a = evaluate(rows, 10), b = evaluate(rows);
    verify(rows, older, a, prior, wrong);
    verify(rows, newer, b, prior, wrong);
    count(v10, a);
    count(v11, b);
    const bin = byMissing[weight[seats[0]]];
    bin.grids++;
    if (!a.result) bin.v10Pending++;
    if (!b.result) bin.v11Pending++;
    assert.ok(a.compatible.every(t => b.compatible.includes(t)));
    if (a.result && b.result) {
      assert.equal(a.result, b.result);
      changes.sameDecision++;
    } else if (a.result) {
      assert.ok(b.compatible.length > 1);
      changes.deferred++;
      bin.deferred++;
    } else if (b.result) {
      assert.equal(a.compatible.length, 0);
      changes.newlyDecided++;
      bin.newlyDecided++;
      examples.newlyDecided ??= example(rows);
    } else changes.bothPending++;
    if (b.compatible.length === 1 && !b.result) {
      assert.equal(prior, 0);
      examples.uniqueButVetoed ??= example(rows);
    }
    let wrongVerdict = false;
    for (const t of b.compatible) {
      if (!older.possible[wrong[t]]) {
        assert.equal(weight[wrong[t]], 5);
        covered.fiveAcrossGroups++;
        if (b.result) covered.fiveAcrossGroupsDecided++;
        if (outcomes.some(u => seats[u] === wrong[t])) {
          covered.fiveIdenticalFalse++;
          if (b.result) covered.fiveIdenticalFalseDecided++;
        }
      }
      if (a.result && a.result !== t) {
        wrongVerdict = true;
        covered.v10WrongWorlds++;
        if (a.result === 6) covered.v10FalseRefund++;
        else if (t === 6) covered.v10AwardOnTrueTie++;
        else covered.v10WrongWinner++;
      }
      if (b.result && b.result !== t) covered.v11WrongWorlds++;
    }
    if (wrongVerdict) covered.v10WrongGrids++;
  }
  assert.deepEqual(v10.decisions, {pending:178117, yes:28009, no:28009, tie:28009});
  assert.equal(v10.compatibleWorlds, 425472);
  assert.equal(covered.v10WrongGrids, changes.deferred);
  assert.equal(covered.v11WrongWorlds, 0);
  assert.equal(covered.fiveIdenticalFalseDecided, 0);
  assert.equal(v11.compatibleWorlds - v10.compatibleWorlds, covered.fiveAcrossGroups);
  assert.equal(v11.decisions.pending, v10.decisions.pending + changes.deferred - changes.newlyDecided);
  assert.equal(examples.v10Failure.v10.result, 3);
  assert.equal(examples.v10Failure.v11.result, 0);
  assert.equal(examples.fullSplit.v11.result, 0);
  assert.equal(examples.mixedFive.v11.result, 2);
  assert.equal(examples.beforeLate.v11.result, 0);
  assert.equal(examples.afterLate.v11.result, 2);
  assert.equal(examples.outsideSix.v11.result, 3);
  return {grids, v10, v11, changes, underV11Coverage: covered, byMissing, examples};
}

if (process.argv[1] && import.meta.url === pathToFileURL(process.argv[1]).href)
  console.log(JSON.stringify(exhaustive()));
