const roundSlots = 9_000;
const fundingLead = 750;
const reportSlots = 2_250;
const thresholds = [15, 25, 40];

export const liveChallengeFeed = 'foundra-aura/devnet-challenges/v1';

export function readLiveChallenge(id) {
  const match = typeof id === 'string' && /^devnet-block-([1-9][0-9]{0,15})-([1-9][0-9]?)$/.exec(id);
  if (!match) return null;
  const cutoff = Number(match[1]);
  const minimumTransactions = Number(match[2]);
  if (!Number.isSafeInteger(cutoff + reportSlots) || cutoff % roundSlots !== 0 ||
      !thresholds.includes(minimumTransactions)) return null;
  return { id, minimumTransactions, acceptBy: cutoff - fundingLead,
    cutoff, reportBy: cutoff + reportSlots };
}

export function liveChallenges(finalizedSlot) {
  if (!Number.isSafeInteger(finalizedSlot) || finalizedSlot <= 0) return [];
  const cutoff = (Math.floor((finalizedSlot + fundingLead) / roundSlots) + 1) * roundSlots;
  if (!Number.isSafeInteger(cutoff + reportSlots)) return [];
  return thresholds.map(threshold => readLiveChallenge(`devnet-block-${cutoff}-${threshold}`));
}
