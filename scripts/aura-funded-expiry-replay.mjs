import assert from 'node:assert/strict';
import { createHash } from 'node:crypto';
import { readFile } from 'node:fs/promises';
import { join } from 'node:path';
import { verifyPilot } from './aura-hosted-audit.mjs';
import { createPacedDevnetRpc } from './aura-hosted-devnet-rpc.mjs';
import { waitForExpiredFunding } from './aura-hosted-funding-retry.mjs';

const [directory, ...extra] = process.argv.slice(2);
assert.ok(directory && !extra.length, 'Usage: node scripts/aura-funded-expiry-replay.mjs EVIDENCE_DIRECTORY');
const readJson = async name => JSON.parse(await readFile(join(directory, `${name}.json`), 'utf8'));
const [journal, manifest, archived] = await Promise.all(
  ['progress', 'manifest', 'verified'].map(readJson),
);
const events = step => journal.events.filter(event => event.step === step);
const only = step => {
  const matches = events(step);
  assert.equal(matches.length, 1, `Expected one ${step} event.`);
  return matches[0];
};

assert.equal(journal.network, 'solana:devnet');
assert.equal(journal.synthetic, true);
assert.equal(archived.status, 'verified');
const offers = events('round-offer');
assert.deepEqual(offers.map(offer => offer.attempt), [1, 2]);
const [original, replacement] = offers;
const refusal = only('hosted-response-unknown');
const wait = only('original-invite-retirement-wait');
const retired = only('replace-expired-offer-once');
const postClose = only('original-invite-absent-after-replacement-close');
assert.equal(refusal.type, 'InviteBlockhashTooOld');
assert.equal(refusal.market, original.market);
assert.equal(refusal.action, 'fund');
assert.equal(refusal.wallet, original.noWallet);
assert.notEqual(original.market, replacement.market);
assert.notEqual(original.blockhash, replacement.blockhash);
for (const field of ['terms', 'yesWallet', 'noWallet', 'yesStake', 'noStake', 'publishers']) {
  assert.deepEqual(original[field], replacement[field], `Replacement changed ${field}.`);
}
const originalSignatures = events('hosted-signed').filter(event => event.market === original.market);
assert.equal(originalSignatures.length, 1);
const [approval] = originalSignatures;
assert.equal(approval.action, 'approve');
assert.equal(approval.wallet, original.yesWallet);
assert.equal(approval.retireAfterBlockHeight, retired.retireAfterBlockHeight);
for (const observation of [wait, retired, postClose]) {
  assert.equal(observation.market, original.market);
  assert.equal(observation.signature, approval.signature);
  assert.equal(observation.blockhash, original.blockhash);
  assert.equal(observation.expiresAtBlockHeight, original.expiresAtBlockHeight);
  assert.equal(observation.retireAfterBlockHeight, retired.retireAfterBlockHeight);
}
assert.equal(postClose.replacementMarket, replacement.market);
const expiry = BigInt(original.expiresAtBlockHeight);
const bound = BigInt(retired.retireAfterBlockHeight);
assert.ok(BigInt(wait.expiryRefusalHeight) < expiry && expiry <= bound);
assert.ok(BigInt(wait.finalizedHeightBefore) <= bound && bound < BigInt(retired.finalizedHeightObserved));

const rpc = createPacedDevnetRpc();
const send = request => request.send({ abortSignal: AbortSignal.timeout(20_000) });
const finalized = { commitment: 'finalized', rewards: false };
const replay = await verifyPilot(rpc, manifest);
assert.equal(replay.markets.length, 1);
assert.equal(archived.markets.length, 1);
const [market] = replay.markets;
const [archivedMarket] = archived.markets;
const observed = JSON.parse(JSON.stringify(market, (_, value) => typeof value === 'bigint' ? value.toString() : value));
assert.deepEqual(observed, { ...archivedMarket, finalizedAccountSlot: observed.finalizedAccountSlot });
assert.equal(replay.deployment.deployedSha256, archived.deployment.deployedSha256);
assert.equal(market.market, replacement.market);
assert.ok(BigInt(retired.finalizedSlot) < market.opening.slot && market.closing.slot < BigInt(postClose.originalStillAbsentSlot));

const retireBlock = await send(rpc.getBlock(BigInt(retired.finalizedSlot), { ...finalized, transactionDetails: 'none' }));
assert.ok(retireBlock?.blockHeight > bound, 'The finalized retirement block did not pass the conservative expiry bound.');
assert.ok(retireBlock.blockHeight <= BigInt(retired.finalizedHeightObserved));
const freshAbsentSlot = await waitForExpiredFunding(rpc, {
  market: original.market, signature: approval.signature, blockhash: original.blockhash,
  expiresAtBlockHeight: expiry, retireAfterBlockHeight: bound,
}, { deadline: Date.now() + 45_000 });
assert.ok(freshAbsentSlot >= BigInt(postClose.originalStillAbsentSlot));

const evidence = JSON.parse(manifest.markets[0].reports[0].evidence);
assert.equal(evidence.slot, evidence.cutoff);
const source = await send(rpc.getBlock(BigInt(evidence.slot), { ...finalized, transactionDetails: 'signatures' }));
assert.equal(source?.blockhash, evidence.blockhash);
assert.equal(source.parentSlot, BigInt(evidence.parentSlot));
assert.equal(source.signatures.length, evidence.count);
assert.equal(createHash('sha256').update(JSON.stringify(source.signatures)).digest('hex'), evidence.signaturesSha256);
assert.ok(evidence.count >= evidence.minimumTransactions && evidence.verdict === 'yes');

const networkFees = [market.opening, ...market.reports, market.closing]
  .reduce((sum, tx) => sum + tx.networkFeeLamports, 0n);
console.log(JSON.stringify({
  status: 'verified', network: replay.deployment.network,
  original: { market: original.market, signature: approval.signature, quoteExpiryHeight: expiry,
    conservativeExpiryHeight: bound, retirementSlot: retired.finalizedSlot, retirementBlockHeight: retireBlock.blockHeight,
    archivedPostCloseAbsenceSlot: postClose.originalStillAbsentSlot, freshAbsenceSlot: freshAbsentSlot },
  source: { slot: evidence.slot, count: evidence.count, signaturesSha256: evidence.signaturesSha256 },
  replacement: { ...market, marketNetworkFeeLamports: networkFees },
}, (_, value) => typeof value === 'bigint' ? value.toString() : value, 2));
