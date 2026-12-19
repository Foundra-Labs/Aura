// SPDX-License-Identifier: MIT
// Copyright (c) 2026 Foundra Labs LLC
import { evaluate } from '../proof/five/grid.mjs';
import { evaluateReserves } from './reserve.mjs';

const names = { 0: 'Pending', 2: 'Yes', 3: 'No', 6: 'Tie' };
function show(label, { compatible, result }) {
  const possible = compatible.map(code => names[code]).join(' or ') || 'no covered outcome';
  console.log(label.padEnd(33), names[result].padEnd(9), '(' + possible + ')');
}

// Fix the whole roster first. A missing report keeps its position.
const primary = [3, 3, 2,  2, 3, 3,  3, 2, 0];
console.log('Five identical errors across all groups. The true result is Yes.');
show('V10, nine primary seats', evaluate(primary, 10));
show('V11, nine primary seats', evaluate(primary));
show('Reserve model, 10 reports', evaluateReserves(primary, [2, 2, 0]));
show('Reserve model, 11 reports', evaluateReserves(primary, [2, 2, 2]));

const grouped = [2, 2, 2,  2, 2, 2,  3, 3, 3];
console.log('\nSix errors in two groups. The true result is No.');
show('Reserve model, 11 reports', evaluateReserves(grouped, [3, 3, 0]));
show('Reserve model, 12 reports', evaluateReserves(grouped, [3, 3, 3]));
