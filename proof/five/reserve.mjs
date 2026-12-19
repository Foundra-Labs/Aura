// Exhaust the three original triads and three precommitted reserves.
// This is a separate reference model. All information passed to decode
// comes from the view. The possible true outcomes are used only for tests.
import assert from 'node:assert/strict';

const A = 0x007, B = 0x038, C = 0x1c0, R = 0xe00, primary = A|B|C;
const size = 1 << 12;
const count = new Uint8Array(size);
const masks = [A|B, B|C, A|C];
for (let i = 1; i < size; i++) {
  count[i] = count[i >> 1] + (i & 1);
  if (count[i] === 5) masks.push(i);
}
assert.equal(masks.length,795);
// Enumerate every subset of each allowed failure mask for the reference oracle.
const oracle = new Uint8Array(size);
for (const mask of masks) {
  for (let x = mask; x; x = (x-1) & mask) oracle[x] = 1;
}
oracle[0] = 1;

function fits(wrong) {
  return count[wrong] <= 5 ||
    (!(wrong & R) && (!(wrong & A) || !(wrong & B) || !(wrong & C)));
}
function decode(y,n,t) {
  const yes = fits(n|t), no = fits(y|t), tie = fits(y|n);
  if (yes + no + tie !== 1) return 0;
  return yes ? 2 : no ? 3 : 6;
}
const byReports = Array.from({length:13}, (_, reports) => ({
  reports, views:0, coveredWorlds:0, decisions:0, targetWorlds:0, targetDecisions:0,
  fiveSameWorlds:0, fiveSameDecisions:0, wrongDecisions:0,
}));

function check(row, result, truth, first, second) {
  const bad = first | second;
  if (!oracle[bad]) {
    if (result === truth) throw Error('Unsupported decision');
    return;
  }
  row.coveredWorlds++;
  if (result && result !== truth) row.wrongDecisions++;
  if (!result && row.reports >= 12) throw Error('Missing worst-case decision');
  if (count[bad & primary] !== 5 || !(bad&A) || !(bad&B) || !(bad&C)) return;
  row.targetWorlds++;
  if (result) row.targetDecisions++;
  if (!first || !second) {
    row.fiveSameWorlds++;
    if (result) row.fiveSameDecisions++;
  }
  if (!result && row.reports >= 11) throw Error('Missing early decision');
}

function visit(seat,y,n,t) {
  if (seat < 12) {
    const bit = 1 << seat;
    visit(seat+1,y,n,t);
    visit(seat+1,y|bit,n,t);
    visit(seat+1,y,n|bit,t);
    visit(seat+1,y,n,t|bit);
    return;
  }
  const row = byReports[count[y|n|t]];
  const result = decode(y,n,t);
  const possible = oracle[n|t] + oracle[y|t] + oracle[y|n];
  if (Boolean(result) !== (possible === 1)) throw Error('Candidate uniqueness mismatch');
  row.views++;
  if (result) row.decisions++;
  check(row,result,2,n,t);
  check(row,result,3,y,t);
  check(row,result,6,y,n);
}
visit(0,0,0,0);
const totals = {};
for (const key of Object.keys(byReports[0]).slice(1))
  totals[key] = byReports.reduce((sum,row)=>sum+row[key],0);
assert.equal(totals.views,4**12);
assert.equal(totals.wrongDecisions,0);
assert.ok(byReports[10].fiveSameWorlds > byReports[10].fiveSameDecisions);
assert.ok(byReports[11].targetWorlds > 0);
assert.ok(byReports[11].coveredWorlds > byReports[11].decisions);
assert.equal(byReports[12].coveredWorlds,byReports[12].decisions);
console.log(JSON.stringify({failureMasks:masks.length,totals,byReports}));
