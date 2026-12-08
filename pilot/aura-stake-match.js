const maximum = (1n << 64n) - 1n;

export function matchStakeCaps(pot, yesCap, noCap) {
  if (![pot, yesCap, noCap].every(amount => typeof amount === 'bigint' && amount >= 0n && amount <= maximum)) return null;
  const yes = pot > noCap ? pot - noCap : 1n;
  if (yes > yesCap || yes >= pot) return null;
  const no = pot - yes;
  return no > noCap ? null : { yes, no };
}
