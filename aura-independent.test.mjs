import assert from 'node:assert/strict';
import { createHash } from 'node:crypto';
import { readFileSync } from 'node:fs';
import test from 'node:test';
import {
  AccountRole, addSignersToTransactionMessage, appendTransactionMessageInstructions,
  createKeyPairSignerFromPrivateKeyBytes, createTransactionMessage, getAddressEncoder,
  getProgramDerivedAddress, lamports, pipe, setTransactionMessageFeePayerSigner,
  signTransactionMessageWithSigners,
} from '@solana/kit';
import { getTransferSolInstruction } from '@solana-program/system';
import { FailedTransactionMetadata, LiteSVM } from 'litesvm';
import {
  challengeAuraProofMarket, closeAuraProofMarket, decodeAuraProofMarket, fundAuraProofMarket,
  reportAuraProofMarket, reviewAuraProofMarket,
} from './aura-proof-market-client.mjs';
import {
  AURA_INDEPENDENT_MARKET_SIZE, decodeAuraIndependentMarket, finalizeAuraIndependentMarket,
  fundAuraIndependentMarket, prepareAuraIndependentMarket, releaseAuraIndependentMarket,
} from './aura-independent-client.mjs';

// Deterministic test signers and synthetic program address, local bank only.
const elf = readFileSync(new URL('./build/aura-independent-market.so', import.meta.url));
const [programKey, yes, no, keeper, stranger, ...panel] = await Promise.all(Array.from({ length: 11 }, (_, i) =>
  createKeyPairSignerFromPrivateKeyBytes(new Uint8Array(32).fill(i + 21))));
const program = programKey.address;
const publishers = panel.slice(0, 3);
const reviewers = panel.slice(3);
const yesStake = 120_000n, noStake = 280_000n, pot = yesStake + noStake;
const cutoff = 10n, reportBy = 20n, challengeBy = 30n, resolveBy = 40n;
const original = ['yes', 'Reading +1'], correction = ['no', 'Reading -1'], other = ['no', 'Reading -2'];
const none = { yes: 0n, no: 0n };

async function setup() {
  const svm = new LiteSVM().withSigverify(true);
  svm.addProgram(program, elf);
  svm.warpToSlot(1n);
  for (const signer of [yes, no, keeper, stranger]) svm.airdrop(signer.address, lamports(100_000_000n));
  assert.equal(AURA_INDEPENDENT_MARKET_SIZE, 952);
  const rent = svm.minimumBalanceForRentExemption(BigInt(AURA_INDEPENDENT_MARKET_SIZE));
  const reserve = svm.minimumBalanceForRentExemption(0n);
  assert.ok(pot < reserve, 'Even the full pot should be insufficient to recreate a wallet');
  const market = await prepareAuraIndependentMarket({
    program, yesWallet: yes.address, noWallet: no.address, yesStake, noStake, walletReserve: reserve,
    publishers: publishers.map(key => key.address), reviewers: reviewers.map(key => key.address),
    acceptBy: 5n, cutoff, reportBy, challengeBy, resolveBy,
    termsDocument: 'Was the synthetic reading positive?', nonce: new Uint8Array(32).fill(1),
  });
  const balance = key => svm.getBalance(key) ?? 0n;
  const snapshot = () => ({
    yes: balance(yes.address), no: balance(no.address), escrow: balance(market.market),
    data: svm.getAccount(market.market).exists ? Buffer.from(svm.getAccount(market.market).data) : null,
  });
  const read = () => decodeAuraIndependentMarket(program, market.market, snapshot().data);
  const fund = () => fundAuraIndependentMarket(market, rent);
  const finalize = finalizeAuraIndependentMarket(market);
  const release = side => releaseAuraIndependentMarket(market, side);
  async function send(ix, signers = [], payer = keeper) {
    const tx = await pipe(createTransactionMessage({ version: 0 }),
      m => setTransactionMessageFeePayerSigner(payer, m),
      m => svm.setTransactionMessageLifetimeUsingLatestBlockhash(m),
      m => appendTransactionMessageInstructions(Array.isArray(ix) ? ix : [ix], m),
      m => addSignersToTransactionMessage(signers, m),
      signTransactionMessageWithSigners);
    const result = svm.sendTransaction(tx);
    svm.expireBlockhash();
    return result;
  }
  async function accept(...args) {
    const result = await send(...args);
    assert.ok(!(result instanceof FailedTransactionMetadata), result.toString());
  }
  async function reject(ix, signers = [], index = 0) {
    const before = snapshot();
    const result = await send(ix, signers);
    assert.ok(result instanceof FailedTransactionMetadata, 'Expected program rejection');
    assert.equal(result.err().index, index, result.toString());
    assert.deepEqual(snapshot(), before);
  }
  async function open() {
    const before = snapshot();
    await accept(fund(), [yes, no]);
    const after = snapshot();
    assert.equal(after.yes, before.yes - rent - yesStake - reserve);
    assert.equal(after.no, before.no - noStake - reserve);
    assert.equal(after.escrow, rent + pot + 2n * reserve);
    const record = await read();
    assert.equal(record.walletReserve, reserve);
    assert.deepEqual(record.due, none);
    assert.equal(record.status, 'funded');
  }
  async function empty(wallet) {
    await accept(getTransferSolInstruction({ source: wallet, destination: stranger.address,
      amount: lamports(balance(wallet.address)) }), [wallet]);
    assert.equal(balance(wallet.address), 0n);
  }
  async function dispute(votes) {
    await open();
    svm.warpToSlot(cutoff);
    for (const publisher of publishers.slice(0, 2)) {
      await accept(reportAuraProofMarket(market, publisher.address, ...original), [publisher]);
    }
    svm.warpToSlot(reportBy);
    await accept(challengeAuraProofMarket(market, no.address, ...correction), [no]);
    await accept(challengeAuraProofMarket(market, yes.address, ...other), [yes]);
    svm.warpToSlot(challengeBy);
    for (const [i, pair] of votes.entries()) {
      await accept(reviewAuraProofMarket(market, reviewers[i].address, ...pair), [reviewers[i]]);
    }
  }
  return { svm, reserve, rent, market, snapshot, read, fund, finalize, release, send, accept, reject, open, empty, dispute };
}

test('funding requires both signatures and the exact signed rent reserve at a valid PDA', async () => {
  const { svm, market, reserve, fund, reject, open, snapshot } = await setup();
  for (const index of [1, 2]) {
    const ix = fund();
    ix.accounts[index].role = AccountRole.WRITABLE;
    await reject(ix, [index === 1 ? no : yes]);
  }
  const changed = fund();
  changed.data[328] ^= 1;
  await reject(changed, [yes, no]);
  const changedReserve = fund();
  changedReserve.data[320] ^= 1;
  await reject(changedReserve, [yes, no]);

  // Re-derive a valid PDA so a wrong reserve cannot fail solely on a seed mismatch.
  const encoder = getAddressEncoder();
  for (const amount of [0n, reserve - 1n, reserve + 1n]) {
    const ix = fund();
    ix.data.writeBigUInt64LE(amount, 320);
    for (let i = 1; ; i++) {
      assert.ok(i <= 255);
      ix.data.fill(i, 80, 112);
      const digest = createHash('sha256').update(ix.data.subarray(0, 328))
        .update(encoder.encode(yes.address)).update(encoder.encode(no.address)).digest();
      const [address, bump] = await getProgramDerivedAddress({ programAddress: program, seeds: ['AUR5', digest] });
      if (bump !== 255) continue;
      ix.accounts[0].address = address;
      await reject(ix, [yes, no]);
      assert.equal(svm.getAccount(address).exists, false);
      break;
    }
  }
  await open();
  await reject(fund(), [yes, no]);
  await assert.rejects(decodeAuraProofMarket(program, market.market, snapshot().data));
  for (const offset of [280, 928, 936, 944]) {
    const bytes = snapshot().data;
    bytes[offset] ^= 1;
    await assert.rejects(decodeAuraIndependentMarket(program, market.market, bytes));
  }
});

test('legacy client and V5 program reject cross-version funding and three-account closing', async () => {
  const { market, rent, open, svm, read, reject } = await setup();
  assert.throws(() => fundAuraProofMarket(market, rent));
  assert.throws(() => closeAuraProofMarket(market));
  const legacy = { ...market, walletReserve: undefined, opening: market.opening.subarray(0, 320) };
  assert.throws(() => finalizeAuraIndependentMarket(legacy));
  assert.throws(() => releaseAuraIndependentMarket(legacy, 'yes'));
  // Exercise the old wire shapes even if a caller bypasses the client guards.
  await reject(fundAuraProofMarket(legacy, svm.minimumBalanceForRentExemption(928n)), [yes, no]);
  await open();
  svm.warpToSlot(reportBy);
  await reject(closeAuraProofMarket(legacy));
  assert.equal((await read()).status, 'funded');
});

for (const [label, drain, first] of [
  ['Yes', [yes], 'no'], ['No', [no], 'yes'], ['both', [yes, no], 'yes'], ['both', [yes, no], 'no'],
]) {
  test(`split evidence refunds with ${label} emptied and ${first} released first`, async () => {
    const { svm, market, snapshot, read, rent, reserve, finalize, release, accept, reject, empty, dispute } = await setup();
    // Two No reviews with different digests cannot override the provisional Yes.
    await dispute([correction, other]);
    for (const wallet of drain) await empty(wallet);
    svm.warpToSlot(resolveBy - 1n);
    await reject(finalize);
    svm.warpToSlot(resolveBy);
    await reject(release(first));
    await reject(reviewAuraProofMarket(market, reviewers[2].address, ...correction), [reviewers[2]]);
    assert.deepEqual(finalize.accounts.map(a => a.address), [market.market]);
    assert.equal(finalize.accounts[0].role, AccountRole.WRITABLE);
    const before = snapshot();
    await accept(finalize);
    const sealed = snapshot();
    assert.equal(sealed.escrow, before.escrow);
    assert.equal(sealed.yes, before.yes);
    assert.equal(sealed.no, before.no);
    const record = await read();
    assert.equal(record.finalSlot, resolveBy);
    assert.equal(record.status, 'refunded-dispute');
    const due = { yes: yesStake + reserve, no: noStake + reserve };
    assert.deepEqual(record.due, due);
    const second = first === 'yes' ? 'no' : 'yes';
    await reject(finalize);
    await reject([release(first), release(first)], [], 1);
    await accept(release(first), [], stranger);
    const partial = snapshot();
    assert.equal(partial[first], before[first] + due[first]);
    assert.equal(partial[second], before[second]);
    assert.equal(partial.escrow, rent + due[second]);
    assert.deepEqual((await read()).due, { ...due, [first]: 0n });
    await reject(release(first));
    await accept(release(second));
    const after = snapshot();
    assert.equal(after.yes, before.yes + due.yes);
    assert.equal(after.no, before.no + due.no);
    assert.equal(after.escrow, rent);
    assert.deepEqual(after.data.subarray(0, 936), sealed.data.subarray(0, 936));
    assert.deepEqual((await read()).released, { yes: true, no: true });
    assert.deepEqual((await read()).due, none);
    await reject(release(second));
  });
}

test('matching reviews pay the winner and return the losing reserve. Close batches roll back on a bad release', async () => {
  const { svm, market, reserve, rent, snapshot, read, finalize, release, accept, reject, empty, dispute } = await setup();
  await dispute([correction, correction]);
  await empty(yes);
  await empty(no);
  svm.warpToSlot(resolveBy);
  const redirected = release('no');
  redirected.accounts[1].address = stranger.address;
  await reject([finalize, release('yes'), redirected], [], 2);
  assert.equal((await read()).status, 'funded');
  await accept(finalize);
  assert.equal((await read()).status, 'paid-no');
  assert.deepEqual((await read()).due, { yes: reserve, no: pot + reserve });
  await reject(redirected);
  const wrongSide = release('yes');
  wrongSide.data.writeBigUInt64LE(1n, 8);
  await reject(wrongSide);
  for (const [op, side] of [[3n, 0n], [6n, 2n]]) {
    const malformed = release('no');
    malformed.data.writeBigUInt64LE(op, 0);
    malformed.data.writeBigUInt64LE(side, 8);
    await reject(malformed);
  }
  await reject(reviewAuraProofMarket(market, reviewers[2].address, ...original), [reviewers[2]]);
  await accept([release('no'), release('yes')], [], stranger);
  assert.equal(snapshot().yes, reserve);
  assert.equal(snapshot().no, pot + reserve);
  assert.equal(snapshot().escrow, rent);
});

test('silent publishers allow an atomic permissionless refund at reportBy', async () => {
  const { svm, reserve, rent, snapshot, read, finalize, release, accept, reject, empty, open } = await setup();
  await open();
  await empty(yes);
  await empty(no);
  svm.warpToSlot(reportBy - 1n);
  await reject(finalize);
  svm.warpToSlot(reportBy);
  await accept([finalize, release('no'), release('yes')]);
  assert.equal((await read()).status, 'refunded-no-quorum');
  assert.equal(snapshot().yes, yesStake + reserve);
  assert.equal(snapshot().no, noStake + reserve);
  assert.equal(snapshot().escrow, rent);
});

test('even a later rent increase blocking one release cannot block finalization or the other release', async () => {
  const { svm, market, reserve, snapshot, read, finalize, release, accept, reject, empty, open, send } = await setup();
  await open();
  svm.warpToSlot(cutoff);
  for (const publisher of publishers.slice(0, 2)) {
    await accept(reportAuraProofMarket(market, publisher.address, ...original), [publisher]);
  }
  await empty(yes);
  await empty(no);
  const raised = svm.getRent();
  raised.lamportsPerByteYear += 100n;
  svm.setRent(raised);
  assert.ok(svm.minimumBalanceForRentExemption(0n) > reserve);
  svm.warpToSlot(challengeBy - 1n);
  await reject(finalize);
  svm.warpToSlot(challengeBy);
  await accept(finalize);
  const sealed = snapshot();
  const failed = await send(release('no'));
  assert.ok(failed instanceof FailedTransactionMetadata);
  assert.match(failed.toString(), /InsufficientFundsForRent/);
  assert.deepEqual(snapshot(), sealed);
  await accept(release('yes'));
  const partial = await read();
  assert.equal(partial.status, 'paid-yes');
  assert.equal(partial.finalSlot, challengeBy);
  assert.equal(snapshot().yes, reserve + pot);
  assert.deepEqual(partial.due, { yes: 0n, no: reserve });
});
