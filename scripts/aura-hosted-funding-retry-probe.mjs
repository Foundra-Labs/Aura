import assert from 'node:assert/strict';
import { createHash, randomBytes } from 'node:crypto';
import * as sdk from '@solana/kit';
import { AURA_PROOF_MARKET_SIZE, createAuraProofMarketCodec } from '../aura-proof-market-codec.mjs';
import { marketTerms, templates } from '../pilot/aura-market-catalog.js';
import { PROOF_MARKET_PROGRAM } from '../pilot/aura-market-deployment.js';
import { verifyDeployment } from './aura-hosted-audit.mjs';
import { createPacedDevnetRpc } from './aura-hosted-devnet-rpc.mjs';
import { waitForExpiredFunding, withExpiredFundingRetry } from './aura-hosted-funding-retry.mjs';

const rpc = createPacedDevnetRpc();
const codec = createAuraProofMarketCodec(sdk);
const confirmed = { commitment: 'confirmed' };
const finalized = { commitment: 'finalized' };
const timeout = () => ({ abortSignal: AbortSignal.timeout(15_000) });
const blockLifetime = async () => (await rpc.getLatestBlockhash(confirmed).send(timeout())).value;
const deployment = await verifyDeployment(rpc);

// The first funded market in 48436970148 is the positive on-chain control.
const landed = {
  market: '5GCRam9ChCHKAN2Sz2yEFXRyUYJkmbKWNEgLAPp2rNie',
  signature: '5qDT4wp8MV1v718pxgHnWoULvXxvna1cCrWeMN3NFBBFCgvU5xwY3x1q28EvMatgnhyiUiUwr4QAnJ4jo21mrPUi',
  blockhash: '9sXTLyYJtd3YkVqsGACtiLBFSVALW2brN2pzhBVJWgLh',
  expiresAtBlockHeight: 518392842n,
  retireAfterBlockHeight: 518392894n,
};
const landedTx = await rpc.getTransaction(sdk.signature(landed.signature), {
  ...finalized, encoding: 'json', maxSupportedTransactionVersion: 0,
}).send(timeout());
assert.ok(landedTx?.meta?.err === null && landedTx.transaction.signatures[0] === landed.signature &&
  landedTx.transaction.message.recentBlockhash === landed.blockhash && landedTx.transaction.message.accountKeys.includes(landed.market));
await assert.rejects(waitForExpiredFunding(rpc, landed, { deadline: Date.now() + 30_000 }), /original funding outcome is unresolved/);

// Generate public identifiers only. The hash of each unsigned draft is a lookup ID, not a transaction signature.
const [yesWallet, noWallet, ...publishers] = Array.from({ length: 5 }, () => sdk.getAddressDecoder().decode(randomBytes(32)));
const termsDocument = marketTerms(templates[0], '', '1');
const rent = await rpc.getMinimumBalanceForRentExemption(BigInt(AURA_PROOF_MARKET_SIZE), confirmed).send(timeout());

async function makeUnsignedDraft(lifetime) {
  const slot = await rpc.getSlot(confirmed).send(timeout());
  const market = await codec.prepare({ program: PROOF_MARKET_PROGRAM, yesWallet, noWallet, publishers, termsDocument,
    yesStake: 30_000n, noStake: 70_000n, acceptBy: slot + 375n, cutoff: slot + 435n, reportBy: slot + 1155n });
  const tx = sdk.compileTransaction(sdk.pipe(sdk.createTransactionMessage({ version: 0 }),
    message => sdk.setTransactionMessageFeePayer(yesWallet, message),
    message => sdk.setTransactionMessageLifetimeUsingBlockhash(lifetime, message),
    message => sdk.appendTransactionMessageInstructions([codec.fund(market, rent)], message)));
  assert.deepEqual(Object.values(tx.signatures), [null, null]);
  return { market: market.market, blockhash: lifetime.blockhash, expiresAtBlockHeight: lifetime.lastValidBlockHeight,
    signature: sdk.getBase58Decoder().decode(createHash('sha512').update(tx.messageBytes).digest()) };
}

const original = await makeUnsignedDraft(await blockLifetime());
const newer = await blockLifetime();
assert.ok(newer.blockhash !== original.blockhash && newer.lastValidBlockHeight > original.expiresAtBlockHeight,
  'The live check requires two distinct blockhash lifetimes.');
const before = await rpc.getEpochInfo(finalized).send(timeout());
assert.ok(before.blockHeight <= original.expiresAtBlockHeight, 'The original draft expired before the live check began.');
const candidate = { ...original, retireAfterBlockHeight: newer.lastValidBlockHeight };
const refusal = new Error('Read-only check declines both drafts without signing.');
const attempts = [];
let replacementSlot;
let after;
await assert.rejects(withExpiredFundingRetry({
  async attempt(number) {
    const draft = number === 1 ? original : await makeUnsignedDraft(await blockLifetime());
    attempts.push({ number, ...draft });
    throw refusal;
  },
  getExpiredCandidate: error => error === refusal ? candidate : undefined,
  waitForExpiredFunding: input => waitForExpiredFunding(rpc, input, { deadline: Date.now() + 150_000 }),
  async onReplacement(input, finalizedSlot) {
    assert.equal(input, candidate);
    assert.equal(replacementSlot, undefined);
    replacementSlot = finalizedSlot;
    after = await rpc.getEpochInfo(finalized).send(timeout());
    assert.ok(finalizedSlot > before.absoluteSlot && after.absoluteSlot >= finalizedSlot && after.blockHeight > candidate.retireAfterBlockHeight);
  },
}), error => error === refusal);
assert.deepEqual(attempts.map(({ number }) => number), [1, 2]);
assert.ok(attempts[1].market !== original.market && attempts[1].blockhash !== original.blockhash && attempts[1].signature !== original.signature);

console.log(JSON.stringify({
  format: 'foundra-aura/devnet-expiry-probe/v1', network: 'solana:devnet', mode: 'no-sign-no-send', deployment,
  landedControl: { ...landed, finalizedSlot: landedTx.slot, replacementAllowed: false },
  before, retirement: { ...candidate, finalizedSlot: replacementSlot, finalizedSlotObserved: after.absoluteSlot,
    finalizedBlockHeightObserved: after.blockHeight }, attempts, replacementCount: 1,
}, (_, value) => typeof value === 'bigint' ? String(value) : value, 2));
