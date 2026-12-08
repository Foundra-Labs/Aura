import { auraProofPayout } from '../aura-proof-market-codec.mjs';

export function settlementStep(snapshot) {
  if (!Number.isSafeInteger(snapshot?.finalizedSlot) || snapshot.finalizedSlot < 0) throw new Error('Invalid finalized slot.');
  const { market, record, finalizedSlot } = snapshot;
  const context = { market, finalizedSlot: String(finalizedSlot), reportBy: String(record.reportBy), reports: record.reports.length };
  if (record.payout) return { ...context, action: 'settled', status: record.status };
  if (BigInt(finalizedSlot) < record.reportBy) return { ...context, action: 'wait' };
  const outcome = record.quorum?.outcome;
  const payout = auraProofPayout(record, outcome);
  return { ...context, action: 'close-ready', outcome: outcome ?? 'no-quorum',
    payoutLamports: { yes: String(payout.yesAmount), no: String(payout.noAmount) } };
}

export async function runSettlementStep(chain, market, submit) {
  const planned = settlementStep(await chain.exportRecord(market));
  if (planned.action !== 'close-ready' || !submit) return planned;
  return { ...planned, action: 'submitted', signature: await submit(market) };
}
