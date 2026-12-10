import assert from 'node:assert/strict';
import { setTimeout as delay } from 'node:timers/promises';
import { address, blockhash, signature } from '@solana/kit';
import { auraDevnetGenesis } from '../pilot/aura-published-feed.mjs';

const finalized = { commitment: 'finalized' };
const timeout = () => ({ abortSignal: AbortSignal.timeout(15_000) });

export async function waitForExpiredFunding(rpc, candidate, { deadline, now = Date.now, sleep = delay }) {
  const market = address(candidate.market);
  const signatureId = signature(candidate.signature);
  const originalHash = blockhash(candidate.blockhash);
  const { expiresAtBlockHeight, retireAfterBlockHeight = expiresAtBlockHeight } = candidate;
  assert.ok(typeof expiresAtBlockHeight === 'bigint' && expiresAtBlockHeight >= 0n &&
    typeof retireAfterBlockHeight === 'bigint' && retireAfterBlockHeight >= 0n, 'Original funding expiry is unresolved.');
  const expiry = retireAfterBlockHeight > expiresAtBlockHeight ? retireAfterBlockHeight : expiresAtBlockHeight;

  assert.equal(await rpc.getGenesisHash().send(timeout()), auraDevnetGenesis, 'Expected Solana devnet RPC.');
  while (now() < deadline) {
    const { blockHeight, absoluteSlot } = await rpc.getEpochInfo(finalized).send(timeout());
    assert.ok(typeof blockHeight === 'bigint' && blockHeight >= 0n && typeof absoluteSlot === 'bigint' && absoluteSlot > 0n,
      'Finalized devnet expiry context is unresolved.');
    if (blockHeight <= expiry) {
      const remaining = deadline - now();
      if (remaining > 0) await sleep(Math.min(2_000, remaining));
      continue;
    }

    const minContextSlot = absoluteSlot;
    const anchored = { ...finalized, minContextSlot };
    const [transaction, statuses, account, validity, marketHistory] = await Promise.all([
      rpc.getTransaction(signatureId, { ...finalized, encoding: 'json', maxSupportedTransactionVersion: 0 }).send(timeout()),
      rpc.getSignatureStatuses([signatureId], { searchTransactionHistory: true }).send(timeout()),
      rpc.getAccountInfo(market, { ...anchored, encoding: 'base64' }).send(timeout()),
      rpc.isBlockhashValid(originalHash, anchored).send(timeout()),
      rpc.getSignaturesForAddress(market, { ...anchored, limit: 1 }).send(timeout()),
    ]);
    assert.ok(transaction === null && Array.isArray(statuses?.value) && statuses.value.length === 1 && statuses.value[0] === null &&
      account?.value === null && validity?.value === false && Array.isArray(marketHistory) && marketHistory.length === 0 &&
      [statuses, account, validity].every(result => typeof result?.context?.slot === 'bigint' && result.context.slot >= minContextSlot),
    'The original funding outcome is unresolved. Do not create a replacement.');
    if (now() < deadline) return absoluteSlot;
    break;
  }
  throw new Error('Finalized funding expiry was not established within the pilot budget. The original offer remains pending.');
}

export async function withExpiredFundingRetry({ attempt, getExpiredCandidate, waitForExpiredFunding, onReplacement }) {
  try {
    return await attempt(1);
  } catch (error) {
    const candidate = getExpiredCandidate(error);
    if (!candidate) throw error;
    const finalizedSlot = await waitForExpiredFunding(candidate);
    await onReplacement(candidate, finalizedSlot);
  }
  return attempt(2);
}
