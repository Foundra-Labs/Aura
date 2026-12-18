// All ordered votes on a fixed set of three alternatives, plus one digest-split control.
// Every run uses a new local bank. The deterministic keys are test-only.
import assert from 'node:assert/strict';
import { createHash } from 'node:crypto';
import { readFileSync } from 'node:fs';
import * as sdk from '@solana/kit';
import { getTransferSolInstruction } from '@solana-program/system';
import { FailedTransactionMetadata, LiteSVM } from 'litesvm';
import {
  AURA_INDEPENDENT_MARKET_SIZE, challengeAuraProofMarket, decodeAuraIndependentMarket,
  finalizeAuraIndependentMarket, fundAuraIndependentMarket, prepareAuraIndependentMarket,
  releaseAuraIndependentMarket, reportAuraProofMarket, reviewAuraProofMarket,
} from '../../aura-independent-client.mjs';

const sha = data => createHash('sha256').update(data).digest('hex');
const elf = readFileSync(new URL('../../build/aura-independent-market.so', import.meta.url));
assert.equal(sha(elf), '1a90c756c404378d0b2904884770197e776a91b1c5b28aac5470f948863a2260');
const [programKey, yes, no, payer, sink, ...panel] = await Promise.all(Array.from({ length: 11 }, (_, i) =>
  sdk.createKeyPairSignerFromPrivateKeyBytes(new Uint8Array(32).fill(i + 21))));
const publishers = panel.slice(0, 3), reviewers = panel.slice(3);
const program = programKey.address;
const rent = new LiteSVM();
const deposit = rent.minimumBalanceForRentExemption(BigInt(AURA_INDEPENDENT_MARKET_SIZE));
const reserve = rent.minimumBalanceForRentExemption(0n);
const yesStake = 120_000n, noStake = 280_000n, pot = yesStake + noStake;
const market = await prepareAuraIndependentMarket({
  program, yesWallet: yes.address, noWallet: no.address, yesStake, noStake, walletReserve: reserve,
  publishers: publishers.map(k => k.address), reviewers: reviewers.map(k => k.address),
  acceptBy: 5n, cutoff: 10n, reportBy: 20n, challengeBy: 30n, resolveBy: 40n,
  termsDocument: 'Was the synthetic reading positive?', nonce: new Uint8Array(32).fill(1),
});
const evidence = {
  Y: ['yes', 'Reading +1'], N: ['no', 'Reading -1'], V: ['void', 'Reading withdrawn'], X: ['no', 'Reading -2'],
};
assert.equal(new Set(Object.values(evidence).map(([, text]) => sha(text))).size, 4);
const label = { Y: 'paid-yes', N: 'paid-no', V: 'refunded-void', '-': 'refunded-dispute' };
const finalize = finalizeAuraIndependentMarket(market);
const release = ['yes', 'no'].map(side => releaseAuraIndependentMarket(market, side));

async function trial(votes, first) {
  const bank = new LiteSVM().withSigverify(true);
  bank.addProgram(program, elf);
  bank.warpToSlot(1n);
  for (const key of [yes, no, payer, sink]) bank.airdrop(key.address, sdk.lamports(100_000_000n));
  const balance = key => bank.getBalance(key) ?? 0n;
  const balances = () => [yes.address, no.address, market.market].map(balance);
  const bytes = () => Buffer.from(bank.getAccount(market.market).data);
  const read = () => decodeAuraIndependentMarket(program, market.market, bytes());
  async function send(ix, signers = [], reject = false) {
    const before = reject && [balances(), bytes()];
    const tx = await sdk.pipe(sdk.createTransactionMessage({ version: 0 }),
      m => sdk.setTransactionMessageFeePayerSigner(payer, m),
      m => bank.setTransactionMessageLifetimeUsingLatestBlockhash(m),
      m => sdk.appendTransactionMessageInstruction(ix, m),
      m => sdk.addSignersToTransactionMessage(signers, m), sdk.signTransactionMessageWithSigners);
    const result = bank.sendTransaction(tx);
    bank.expireBlockhash();
    assert.equal(result instanceof FailedTransactionMetadata, reject, result.toString());
    if (reject) {
      assert.equal(result.err().index, 0, result.toString());
      assert.deepEqual([balances(), bytes()], before);
    }
  }
  await send(fundAuraIndependentMarket(market, deposit), [yes, no]);
  bank.warpToSlot(market.cutoff);
  for (const p of publishers.slice(0, 2)) await send(reportAuraProofMarket(market, p.address, ...evidence.Y), [p]);
  bank.warpToSlot(market.reportBy);
  await send(challengeAuraProofMarket(market, no.address, ...evidence.N), [no]);
  await send(challengeAuraProofMarket(market, yes.address, ...evidence.V), [yes]);
  // The extra control also records another No digest in the open challenger slot.
  if (votes.includes('X')) await send(challengeAuraProofMarket(market, sink.address, ...evidence.X), [sink]);
  bank.warpToSlot(market.challengeBy);
  for (const [i, key] of reviewers.entries()) {
    if (votes[i] !== '-') await send(reviewAuraProofMarket(market, key.address, ...evidence[votes[i]]), [key]);
  }
  const reviews = (await read()).reviews;
  assert.deepEqual(reviews.map(r => [r.publisher, r.outcome, r.evidenceHash.toString('hex')]),
    [...votes].flatMap((v, i) => v === '-' ? [] : [[reviewers[i].address, evidence[v][0], sha(evidence[v][1])]]));
  for (const key of [yes, no]) await send(getTransferSolInstruction({
    source: key, destination: sink.address, amount: sdk.lamports(balance(key.address)),
  }), [key]);
  const expected = [0n, 0n, deposit + pot + 2n * reserve];
  assert.deepEqual(balances(), expected);
  bank.warpToSlot(market.resolveBy - 1n);
  await send(finalize, [], true);
  bank.warpToSlot(market.resolveBy);
  await send(release[first], [], true);
  if (process.argv.includes('--witness')) {
    // Capture pre-decision values directly from the signed local execution.
    assert.equal(votes, '---');
    const owner = bank.getAccount(market.market).programAddress;
    assert.equal(owner, program);
    const key = value => Buffer.from(sdk.getAddressEncoder().encode(value)).toString('hex');
    console.log(JSON.stringify({ slot: Number(market.resolveBy), owner: key(owner),
      market: key(market.market), lamports: Number(balance(market.market)), data: bytes().toString('hex') }));
    return;
  }
  await send(finalize);
  assert.deepEqual(balances(), expected);
  // Independent oracle over candidate identities. Abstention never forms a quorum.
  const winner = [...votes].find(v => v !== '-' && votes.indexOf(v) !== votes.lastIndexOf(v)) ?? '-';
  const due = { yes: reserve + (winner === 'Y' ? pot : winner === 'N' ? 0n : yesStake),
    no: reserve + (winner === 'N' ? pot : winner === 'Y' ? 0n : noStake) };
  const released = { yes: false, no: false };
  const sealed = await read();
  assert.equal(sealed.status, label[winner]);
  assert.equal(sealed.finalSlot, market.resolveBy);
  assert.deepEqual(sealed.released, released);
  assert.deepEqual(sealed.due, due);
  await send(finalize, [], true);
  for (const i of [first, 1 - first]) {
    const side = i === 0 ? 'yes' : 'no';
    await send(release[i]);
    expected[i] += due[side];
    expected[2] -= due[side];
    released[side] = true;
    due[side] = 0n;
    assert.deepEqual(balances(), expected);
    const record = await read();
    assert.equal(record.status, sealed.status);
    assert.deepEqual(record.released, released);
    assert.deepEqual(record.due, due);
    await send(release[i], [], true);
  }
  assert.equal(balances()[2], deposit);
  return { status: sealed.status, balances: balances() };
}

async function bothOrders(votes) {
  const a = await trial(votes, 0);
  assert.deepEqual(await trial(votes, 1), a);
  return a;
}
if (process.argv.includes('--witness')) {
  await trial('---', 0);
} else {
  const choices = '-YNV', counts = {}, outcomes = {}, triples = {};
  for (const a of choices) for (const b of choices) for (const c of choices) {
    const votes = a + b + c;
    const { status, balances } = await bothOrders(votes);
    triples[votes] = status;
    counts[status] = (counts[status] ?? 0) + 1;
    outcomes[status] ??= balances;
    assert.deepEqual(balances, outcomes[status]);
  }
  assert.deepEqual(counts, { 'paid-yes': 10, 'paid-no': 10, 'refunded-void': 10, 'refunded-dispute': 34 });
  const split = await bothOrders('NX-');
  assert.equal(split.status, 'refunded-dispute');
  assert.deepEqual(split.balances, outcomes['refunded-dispute']);
  console.log(JSON.stringify({
    elfSha256: sha(elf), unit: 'lamports', balanceOrder: ['yes', 'no', 'market'],
    candidates: { '-': 'abstain', ...evidence }, ordersPerTriple: 2, banks: 2 * (Object.keys(triples).length + 1),
    counts, outcomes, triples, splitDigestControl: { votes: 'NX-', ...split },
  }, (_, value) => typeof value === 'bigint' ? Number(value) : value));
}
