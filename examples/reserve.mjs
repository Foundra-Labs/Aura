// SPDX-License-Identifier: MIT
// Copyright (c) 2026 Foundra Labs LLC
// Research example for Foundra.AuraFive.Reserve.resolve. This file does
// not authenticate reports, enroll observers, or authorize transactions.

const outcomes = [2, 3, 6];

function validate(rows) {
  if (!Array.isArray(rows)) throw new TypeError('Expected an array of seat codes');
  for (const code of rows) {
    if (code !== 0 && code !== 2 && code !== 3 && code !== 6)
      throw new TypeError('Use 0 (silent), 2 (Yes), 3 (No) or 6 (Tie)');
  }
}

// Primaries are fixed in the order AAA BBB CCC. Reserves must include
// an explicit zero for each silent position on the prearranged roster.
export function evaluateReserves(primary, reserves) {
  validate(primary);
  validate(reserves);
  if (primary.length !== 9) throw new RangeError('Expected three primary groups of three');
  const compatible = [];
  for (const candidate of outcomes) {
    let wrong = 0;
    let affectedGroups = 0;
    for (let i = 0; i < 9; i++) {
      if (primary[i] !== 0 && primary[i] !== candidate) {
        wrong++;
        affectedGroups |= 1 << Math.floor(i / 3);
      }
    }
    let reserveWrong = 0;
    for (const code of reserves) {
      if (code !== 0 && code !== candidate) reserveWrong++;
    }
    const anywhere = wrong + reserveWrong <= 5;
    const grouped = affectedGroups !== 0b111 && reserveWrong === 0;
    if (anywhere || grouped) compatible.push(candidate);
  }
  return { compatible, result: compatible.length === 1 ? compatible[0] : 0 };
}
