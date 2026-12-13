import assert from 'node:assert/strict';
import { readFileSync } from 'node:fs';
import {
  AccountRole, addSignersToTransactionMessage, appendTransactionMessageInstructions, createTransactionMessage,
  generateKeyPairSigner, lamports, pipe, setTransactionMessageFeePayerSigner, signTransactionMessageWithSigners,
} from '@solana/kit';
import { FailedTransactionMetadata, LiteSVM } from 'litesvm';
import { preparePrivateTerms, readPrivateTerms } from './head-to-head-client.mjs';
import {
  AURA_PROOF_MARKET_SIZE, closeAuraProofMarket, decodeAuraProofMarket, fundAuraProofMarket, matchesAuraProofEvidence,
  matchesAuraProofTerms, prepareAuraProofMarket, readAuraProofMarket, reportAuraProofMarket,
} from './aura-proof-market-client.mjs';

const svm = new LiteSVM().withSigverify(true);
const [program, yes, no, relayer, outsider, ...publishers] =
  await Promise.all(Array.from({ length: 8 }, () => generateKeyPairSigner()));
svm.addProgram(program.address, readFileSync(new URL('./build/aura-proof-market.so', import.meta.url)));
for (const wallet of [yes, no, relayer]) svm.airdrop(wallet.address, lamports(100_000_000n));
const start = svm.getClock().slot;
const termsDocument = JSON.stringify({
  question: 'Did an address in the agreed list make a confirmed transfer during the window?',
  source: 'Bitcoin block data and the address list committed in these terms',
  sourceRevision: 'The address list is fixed at funding',
  minimumConfirmations: 6,
  unavailableEvidence: 'Void',
});
const proofDocument = JSON.stringify({ observation: 'Synthetic outcome evidence', snapshot: 'fixture-1' });
const alternateEvidence = JSON.stringify({ observation: 'Different evidence', snapshot: 'fixture-2' });
const fields = { program: program.address, yesWallet: yes.address, noWallet: no.address,
  publishers: publishers.map(publisher => publisher.address), termsDocument,
  acceptBy: start + 5n, cutoff: start + 10n, reportBy: start + 30n,
  yesStake: 120_000n, noStake: 280_000n,
};
const rent = svm.minimumBalanceForRentExemption(BigInt(AURA_PROOF_MARKET_SIZE));

async function send(instruction, signers = []) {
  const tx = await pipe(createTransactionMessage({ version: 0 }),
    message => setTransactionMessageFeePayerSigner(relayer, message),
    message => svm.setTransactionMessageLifetimeUsingLatestBlockhash(message),
    message => appendTransactionMessageInstructions([instruction], message),
    message => addSignersToTransactionMessage(signers, message),
    signTransactionMessageWithSigners);
  const result = svm.sendTransaction(tx);
  svm.expireBlockhash();
  return result;
}

function assertOk(result) {
  assert.ok(!(result instanceof FailedTransactionMetadata), result.toString());
  return result;
}

function balances(market) {
  return [market.yesWallet, market.noWallet, market.market].map(key => svm.getBalance(key) ?? 0n);
}

function readBytes(market) {
  return Buffer.from(svm.getAccount(market.market).data);
}

async function requireRejection(market, instruction, signers = []) {
  const priorBalances = balances(market);
  const priorAccount = svm.getAccount(market.market);
  const result = await send(instruction, signers);
  assert.ok(result instanceof FailedTransactionMetadata);
  assert.deepEqual(balances(market), priorBalances);
  const account = svm.getAccount(market.market);
  assert.equal(account.exists, priorAccount.exists);
  if (account.exists) assert.deepEqual(Buffer.from(account.data), Buffer.from(priorAccount.data));
  return result;
}

const privateTerms = preparePrivateTerms(termsDocument);
const [yesMarket, noMarket, voidMarket, disputedMarket] = await Promise.all(
  Array.from({ length: 4 }, () => prepareAuraProofMarket(fields)),
);
const silentMarket = await prepareAuraProofMarket({ ...fields, termsDocument: privateTerms });
const expiredOffer = await prepareAuraProofMarket(fields);
const retriedMarket = await prepareAuraProofMarket({ ...fields, noWallet: outsider.address, noStake: 3_000_000n });
assert.equal(readPrivateTerms(privateTerms, silentMarket.termsHash).toString(), termsDocument);
assert.equal(matchesAuraProofTerms(silentMarket, termsDocument), false);
const independentlyPrepared = await prepareAuraProofMarket({ ...fields, nonce: yesMarket.nonce });
assert.equal(independentlyPrepared.market, yesMarket.market);
assert.ok(matchesAuraProofTerms(yesMarket, termsDocument));
assert.equal(matchesAuraProofTerms(yesMarket, termsDocument + '\n'), false);
const changedTerms = fundAuraProofMarket(yesMarket, rent);
changedTerms.data[48] ^= 1;
await requireRejection(yesMarket, changedTerms, [yes, no]);
await requireRejection(yesMarket, fundAuraProofMarket(yesMarket, rent - 1n), [yes, no]);
await requireRejection(yesMarket, fundAuraProofMarket(yesMarket, rent + 1n), [yes, no]);
for (const [absentIndex, participant] of [[1, no], [2, yes]]) {
  const withoutSignature = fundAuraProofMarket(yesMarket, rent);
  withoutSignature.accounts[absentIndex].role = AccountRole.WRITABLE;
  await requireRejection(yesMarket, withoutSignature, [participant]);
}

// Failed funding must roll back the PDA creation, rent deposit and first stake transfer.
svm.airdrop(outsider.address, lamports(2_000_000n));
const failedStakeTransfer = await requireRejection(retriedMarket, fundAuraProofMarket(retriedMarket, rent), [yes, outsider]);
assert.match(failedStakeTransfer.meta().logs().join('\n'), /Transfer: insufficient lamports.*need 3000000/);
svm.airdrop(outsider.address, lamports(2_000_000n));

const accountReads = [];
const rpc = {
  getAccountInfo(key, config) {
    assert.deepEqual(config, { commitment: 'finalized', encoding: 'base64' });
    accountReads.push(key);
    const account = svm.getAccount(key);
    return { async send() {
      return { context: { slot: svm.getClock().slot }, value: account.exists ? {
        owner: account.programAddress, executable: account.executable,
        data: [Buffer.from(account.data).toString('base64'), 'base64'],
      } : null };
    } };
  },
};

const markets = [yesMarket, noMarket, voidMarket, disputedMarket, silentMarket, retriedMarket];
const funded = new Map();
svm.warpToSlot(fields.acceptBy - 1n);
for (const market of markets) {
  const prior = balances(market);
  assertOk(await send(fundAuraProofMarket(market, rent), [yes, market === retriedMarket ? outsider : no]));
  assert.deepEqual(balances(market), [prior[0] - rent - market.yesStake,
    prior[1] - market.noStake, rent + market.yesStake + market.noStake]);
  const opened = await readAuraProofMarket(rpc, program.address, market.market);
  assert.equal(opened.status, 'funded');
  assert.ok(matchesAuraProofTerms(opened, market === silentMarket ? privateTerms : termsDocument));
  assert.deepEqual(opened.reports, []);
  funded.set(market.market, readBytes(market));
}
await requireRejection(yesMarket, fundAuraProofMarket(yesMarket, rent), [yes, no]);
svm.warpToSlot(fields.acceptBy);
await requireRejection(expiredOffer, fundAuraProofMarket(expiredOffer, rent), [yes, no]);
svm.warpToSlot(fields.cutoff - 1n);
await requireRejection(yesMarket, closeAuraProofMarket(yesMarket));
await requireRejection(yesMarket, reportAuraProofMarket(yesMarket, publishers[0].address, 'yes', proofDocument), [publishers[0]]);

svm.warpToSlot(fields.cutoff);
const wrongPublisher = reportAuraProofMarket(yesMarket, publishers[0].address, 'yes', proofDocument);
wrongPublisher.accounts[1].address = outsider.address;
await requireRejection(yesMarket, wrongPublisher, [outsider]);
const revisedTerms = reportAuraProofMarket(yesMarket, publishers[0].address, 'yes', proofDocument);
revisedTerms.data[24] ^= 1;
await requireRejection(yesMarket, revisedTerms, [publishers[0]]);

async function report(market, index, outcome, evidence = proofDocument) {
  const publisher = publishers[index];
  const prior = balances(market);
  assertOk(await send(reportAuraProofMarket(market, publisher.address, outcome, evidence), [publisher]));
  assert.deepEqual(balances(market), prior);
}

await report(yesMarket, 0, 'yes');
await requireRejection(yesMarket, reportAuraProofMarket(yesMarket, publishers[0].address, 'no', alternateEvidence), [publishers[0]]);
await report(yesMarket, 1, 'yes');
await report(noMarket, 0, 'no');
await report(noMarket, 2, 'no');
await report(voidMarket, 1, 'void');
await report(voidMarket, 2, 'void');
await report(disputedMarket, 0, 'yes');
await report(disputedMarket, 1, 'yes', alternateEvidence);
await report(disputedMarket, 2, 'no');
svm.warpToSlot(fields.reportBy - 1n);
await report(yesMarket, 2, 'no', alternateEvidence);
await requireRejection(yesMarket, closeAuraProofMarket(yesMarket));

svm.warpToSlot(fields.reportBy);
await requireRejection(silentMarket, reportAuraProofMarket(silentMarket, publishers[0].address, 'yes', proofDocument), [publishers[0]]);
const excess = 2_000_000n;
svm.airdrop(yesMarket.market, lamports(excess));
const closing = [
  [yesMarket, 'paid-yes', 400_000n, 0n, 2],
  [noMarket, 'paid-no', 0n, 400_000n, 2],
  [voidMarket, 'refunded-void', 120_000n, 280_000n, 2],
  [disputedMarket, 'refunded-no-quorum', 120_000n, 280_000n, 0],
  [silentMarket, 'refunded-no-quorum', 120_000n, 280_000n, 0],
  [retriedMarket, 'refunded-no-quorum', retriedMarket.yesStake, retriedMarket.noStake, 0],
];
const compute = [];
for (const [market, status, yesAmount, noAmount, matchedReports] of closing) {
  const prior = balances(market);
  const beforeClose = readBytes(market);
  const original = funded.get(market.market);
  assert.deepEqual(beforeClose.subarray(8, 48), original.subarray(8, 48));
  assert.deepEqual(beforeClose.subarray(56, 288), original.subarray(56, 288));
  const result = assertOk(await send(closeAuraProofMarket(market)));
  compute.push(Number(result.computeUnitsConsumed()));
  assert.deepEqual(balances(market), [prior[0] + yesAmount, prior[1] + noAmount,
    rent + (market === yesMarket ? excess : 0n)]);
  const closed = readBytes(market);
  assert.deepEqual(closed.subarray(8, 48), beforeClose.subarray(8, 48));
  assert.deepEqual(closed.subarray(56), beforeClose.subarray(56));
  const reads = accountReads.length;
  const audit = await readAuraProofMarket(rpc, program.address, market.market);
  assert.deepEqual(accountReads.slice(reads), [market.market]);
  assert.equal(audit.status, status);
  assert.equal(audit.finalSlot, fields.reportBy);
  if (market === yesMarket) assert.equal(audit.reports[2].slot, fields.reportBy - 1n);
  assert.deepEqual(audit.payout, { yesAmount, noAmount });
  assert.ok(matchesAuraProofTerms(audit, market === silentMarket ? privateTerms : termsDocument));
  assert.equal(audit.quorum?.publishers.length ?? 0, matchedReports);
  assert.equal(matchesAuraProofEvidence(audit, proofDocument), matchedReports > 0);
  assert.equal(matchesAuraProofEvidence(audit, alternateEvidence), false);
  await requireRejection(market, closeAuraProofMarket(market));
  if (matchedReports === 0) {
    const publisher = publishers[0];
    await requireRejection(market, reportAuraProofMarket(market, publisher.address, 'yes', proofDocument), [publisher]);
  }
}

const alteredAccount = readBytes(yesMarket);
alteredAccount[120] ^= 1;
await assert.rejects(() => decodeAuraProofMarket(program.address, yesMarket.market, alteredAccount), /does not commit/);
await assert.rejects(() => readAuraProofMarket(rpc, relayer.address, yesMarket.market), /trusted Aura program/);
console.log(JSON.stringify({ accountBytes: AURA_PROOF_MARKET_SIZE, rentLamports: rent.toString(),
  verified: closing.map(([, status]) => status), maxClosingComputeUnits: Math.max(...compute) }, null, 2));
