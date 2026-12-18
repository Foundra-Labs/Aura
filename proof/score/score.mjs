// V6 research client and signed LiteSVM checks. All keys and events are synthetic.
import assert from 'node:assert/strict';
import { createHash } from 'node:crypto';
import { readFileSync } from 'node:fs';
import * as sdk from '@solana/kit';
import { getTransferSolInstruction } from '@solana-program/system';
import { FailedTransactionMetadata, LiteSVM } from 'litesvm';
import {
  AURA_INDEPENDENT_MARKET_SIZE, challengeAuraProofMarket, finalizeAuraIndependentMarket,
  fundAuraIndependentMarket, prepareAuraIndependentMarket, releaseAuraIndependentMarket,
  reportAuraProofMarket, reviewAuraProofMarket,
} from '../../aura-independent-client.mjs';

const sha = bytes => createHash('sha256').update(bytes).digest();
const encode = key => Buffer.from(sdk.getAddressEncoder().encode(key.address));
const addresses = keys => keys.map(key => key.address);
function words(...values) {
  const out = Buffer.alloc(values.length * 8);
  values.forEach((n, i) => out.writeBigUInt64LE(BigInt(n), 8 * i));
  return out;
}
const [programKey, yes, no, payer, sink, ...panel] = await Promise.all(Array.from({ length: 14 }, (_, i) =>
  sdk.createKeyPairSignerFromPrivateKeyBytes(new Uint8Array(32).fill(i + 21))));
const program = programKey.address;
const publishers = panel.slice(0, 3), reviewers = panel.slice(3, 6), sources = panel.slice(6);
const rent = new LiteSVM();
const minimum = size => rent.minimumBalanceForRentExemption(BigInt(size));
const reserve = minimum(0), deposit = minimum(1120);
const yesStake = 120_000n, noStake = 280_000n, pot = yesStake + noStake;
const terms = {
  program, yesWallet: yes.address, noWallet: no.address, yesStake, noStake, walletReserve: reserve,
  publishers: addresses(publishers), reviewers: addresses(reviewers),
  acceptBy: 5n, cutoff: 10n, reportBy: 20n, challengeBy: 30n, resolveBy: 40n,
  termsDocument: 'Synthetic match #17. Did A finish with a higher score than B?',
};

// Extend the V5 fields. Only the V6 PDA and V6 deposit go on the wire.
async function prepare(roster) {
  for (let i = 1; i <= 255; i++) {
    let base;
    try {
      base = await prepareAuraIndependentMarket({ ...terms, nonce: new Uint8Array(32).fill(i) });
    } catch (e) {
      if (e.message.includes('required PDA bump')) continue;
      throw e;
    }
    const opening = Buffer.concat([base.opening, ...roster.map(encode)]);
    assert.equal(opening.length, 424);
    const seed = sha(Buffer.concat([opening, encode(yes), encode(no)]));
    const [address, bump] = await sdk.getProgramDerivedAddress({ programAddress: program, seeds: ['AUR6', seed] });
    if (bump !== 255) continue;
    const fund = fundAuraIndependentMarket(base, minimum(AURA_INDEPENDENT_MARKET_SIZE));
    fund.accounts[0].address = address;
    fund.data = Buffer.concat([opening, words(deposit)]);
    return { ...base, opening, market: address, fund };
  }
  assert.fail('No matching PDA nonce');
}
const market = await prepare(sources);
const document = (scores, hash = market.termsHash) => Buffer.concat([hash, words(...scores)]);
function attest(index, scores, key = sources[index]) {
  return { programAddress: program, accounts: [
    { address: market.market, role: sdk.AccountRole.WRITABLE },
    { address: key.address, role: sdk.AccountRole.READONLY_SIGNER },
  ], data: Buffer.concat([words(7, index), document(scores)]) };
}
const finalize = finalizeAuraIndependentMarket(market);
const release = ['yes', 'no'].map(side => releaseAuraIndependentMarket(market, side));
const elf = readFileSync(new URL('../../build/aura-score-market.so', import.meta.url));
const Y = [3, 1], N = [1, 3], T = [2, 2], other = [4, 1];
const candidates = {
  Y: ['yes', document(Y)], N: ['no', document(N)], V: ['void', document(Y)],
  badYes: ['yes', document(N)], badNo: ['no', document(Y)], tie: ['yes', document(T)],
  stale: ['yes', document(other)], wrongTerms: ['yes', document(Y, Buffer.alloc(32, 1))],
};
const repeat = scores => [scores, scores, scores];
// Each disputed vote is either the original proposal or the single recorded alternative.
const cases = [
  { name: 'yes', expected: 2 },
  { name: 'no', proposal: 'N', scores: repeat(N), expected: 3 },
  { name: 'upheld', challenge: 'badNo', votes: ['Y', 'Y'], expected: 2 },
  { name: 'reversed-no', challenge: 'N', votes: ['N', 'N'], scores: repeat(N), expected: 3 },
  { name: 'reversed-yes', proposal: 'N', challenge: 'Y', votes: ['Y', 'Y'], expected: 2 },
  { name: 'contrary-yes', proposal: 'badYes', scores: repeat(N) },
  { name: 'contrary-no', proposal: 'badNo' },
  { name: 'contrary-review', challenge: 'badNo', votes: ['badNo', 'badNo'] },
  { name: 'wrong-digest', proposal: 'stale' },
  { name: 'wrong-review-digest', challenge: 'stale', votes: ['stale', 'stale'] },
  { name: 'wrong-terms-in-document', proposal: 'wrongTerms' },
  { name: 'tie', proposal: 'tie', scores: repeat(T) },
  { name: 'void', proposal: 'V' },
  { name: 'no-publisher-pair', reports: 1 },
  { name: 'no-review', challenge: 'N' },
  { name: 'split-review', challenge: 'N', votes: ['Y', 'N'] },
  { name: 'split-digest', challenge: 'stale', votes: ['Y', 'stale'] },
  { name: 'missing-source', scores: [Y, Y, null] },
  { name: 'missing-all', scores: [null, null, null] },
  { name: 'different-winners', scores: [Y, N, Y] },
  { name: 'different-scores', scores: [Y, Y, other] },
  { name: 'source-revision', conflict: true },
];

// Compare the complete 1,120-byte markets just before finalization. Only the
// two vote words may differ, including across both payment orders.
let commonInput;
function checkFixedScore(name, bytes) {
  if (name !== 'upheld' && name !== 'contrary-review') return;
  const normalized = Buffer.from(bytes);
  for (const row of [1, 2]) {
    const vote = 784 + 48 * row;
    assert.equal(bytes.readBigUInt64LE(vote), name === 'upheld' ? 2n : 3n);
    assert.deepEqual(bytes.subarray(vote + 16, vote + 48), sha(document(Y)));
    normalized.writeBigUInt64LE(0n, vote);
  }
  commonInput ??= normalized;
  assert.deepEqual(normalized, commonInput);
}

let rejected = 0;
async function trial({ name, proposal = 'Y', reports = 2, challenge, votes = [], scores = repeat(Y),
  conflict = false, expected = 6 }, first, controls) {
  const bank = new LiteSVM().withSigverify(true);
  bank.addProgram(program, elf);
  bank.warpToSlot(1n);
  for (const key of [yes, no, payer, sink]) bank.airdrop(key.address, sdk.lamports(100_000_000n));
  const balance = key => bank.getBalance(key) ?? 0n;
  const balances = () => [yes.address, no.address, market.market].map(balance);
  const bytes = () => Buffer.from(bank.getAccount(market.market).data);
  const word = offset => bytes().readBigUInt64LE(offset);
  const snapshot = () => [balances(), bank.getAccount(market.market).exists ? bytes() : null];
  async function send(ix, signers = [], reject = false) {
    const before = reject && snapshot();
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
      assert.deepEqual(snapshot(), before);
      rejected++;
    }
  }
  if (controls) {
    for (const key of [yes, no, publishers[1], reviewers[2], sources[0]]) {
      const overlap = await prepare([sources[0], sources[1], key]);
      await send(overlap.fund, [yes, no], true);
      assert.equal(bank.getAccount(overlap.market).exists, false);
    }
    const wrong = { ...market.fund, data: Buffer.from(market.fund.data) };
    wrong.data[424] ^= 1;
    await send(wrong, [yes, no], true);
  }
  await send(market.fund, [yes, no]);
  const funded = deposit + pot + 2n * reserve;
  assert.deepEqual(balances(), [100_000_000n - yesStake - deposit - reserve, 100_000_000n - noStake - reserve, funded]);
  assert.equal(bytes().length, 1120);
  assert.equal(word(280), 6n);
  assert.equal(word(928), reserve);
  assert.deepEqual(bytes().subarray(952, 1048), Buffer.concat(sources.map(encode)));
  assert.deepEqual(bytes().subarray(1048), Buffer.alloc(72));

  bank.warpToSlot(terms.cutoff - 1n);
  await send(attest(0, Y), [sources[0]], true);
  bank.warpToSlot(terms.cutoff);
  if (controls) {
    for (const key of [sources[1], yes, publishers[0], reviewers[0], sink]) await send(attest(0, Y, key), [key], true);
    const unsigned = attest(0, Y);
    unsigned.accounts[1].role = sdk.AccountRole.READONLY;
    await send(unsigned, [], true);
    await send(attest(3, Y, sources[0]), [sources[0]], true);
    const wrong = attest(0, Y);
    wrong.data[16] ^= 1;
    await send(wrong, [sources[0]], true);
  }
  async function record(i) {
    const pair = scores[i];
    if (!pair) return;
    const offset = 1048 + 24 * i;
    await send(attest(i, pair), [sources[i]]);
    assert.deepEqual(bytes().subarray(offset, offset + 24), words(1, ...pair));
    const before = snapshot();
    await send(attest(i, pair), [sources[i]]);
    assert.deepEqual(snapshot(), before);
  }
  await record(0);
  for (const key of publishers.slice(0, reports))
    await send(reportAuraProofMarket(market, key.address, ...candidates[proposal]), [key]);
  bank.warpToSlot(terms.reportBy);
  await record(1);
  if (challenge) await send(challengeAuraProofMarket(market, no.address, ...candidates[challenge]), [no]);
  bank.warpToSlot(terms.challengeBy);
  for (const [i, candidate] of votes.entries()) {
    const key = reviewers[i + 1];
    await send(reviewAuraProofMarket(market, key.address, ...candidates[candidate]), [key]);
  }
  for (const key of [yes, no]) await send(getTransferSolInstruction({
    source: key, destination: sink.address, amount: sdk.lamports(balance(key.address)),
  }), [key]);
  const ledger = [0n, 0n, funded];
  assert.deepEqual(balances(), ledger);
  bank.warpToSlot(terms.resolveBy - 1n);
  await record(2);
  if (conflict) {
    for (const revised of [other, Y]) {
      await send(attest(1, revised), [sources[1]]);
      assert.equal(word(1072), 2n);
    }
  }
  await send(finalize, [], true);
  bank.warpToSlot(terms.resolveBy);
  await send(attest(2, Y), [sources[2]], true);
  await send(release[first], [], true);
  checkFixedScore(name, bytes());
  await send(finalize);
  assert.equal(word(0), BigInt(expected));
  assert.equal(word(48), terms.resolveBy);
  assert.deepEqual(balances(), ledger);
  await send(attest(0, N), [sources[0]], true);
  await send(finalize, [], true);
  const saved = bytes();
  const amounts = [reserve + (expected === 2 ? pot : expected === 3 ? 0n : yesStake),
    reserve + (expected === 3 ? pot : expected === 2 ? 0n : noStake)];
  for (const i of [first, 1 - first]) {
    await send(release[i]);
    ledger[i] += amounts[i];
    ledger[2] -= amounts[i];
    assert.deepEqual(balances(), ledger);
    saved.writeBigUInt64LE(1n, 936 + 8 * i);
    assert.deepEqual(bytes(), saved);
    await send(release[i], [], true);
  }
  assert.equal(ledger[2], deposit);
  return { status: Number(word(0)), balances: balances().map(Number) };
}

const decisions = {}, balances = {}, counts = { yes: 0, no: 0, refund: 0 };
for (const test of cases) {
  try {
    const a = await trial(test, 0, test === cases[0]);
    assert.deepEqual(await trial(test, 1, false), a);
    const label = { 2: 'yes', 3: 'no', 6: 'refund' }[a.status];
    decisions[test.name] = label;
    counts[label]++;
    balances[label] ??= a.balances;
    assert.deepEqual(a.balances, balances[label]);
  } catch (e) {
    throw new Error(test.name + ' failed', { cause: e });
  }
}
console.log(JSON.stringify({ elfSha256: sha(elf).toString('hex'), scenarios: cases.length, ordersPerScenario: 2,
  banks: cases.length * 2, expectedRejectionsChecked: rejected, counts, decisions, balances,
  fixedScore: { scores: Y, reviewWordsMasked: [832, 880], marketSha256: sha(commonInput).toString('hex'),
    yesReviews: decisions.upheld, noReviews: decisions['contrary-review'] },
  unit: 'lamports', balanceOrder: ['yes', 'no', 'market'] }));
