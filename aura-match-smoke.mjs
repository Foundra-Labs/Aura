import assert from 'node:assert/strict';
import { readFileSync } from 'node:fs';
import {
  appendTransactionMessageInstructions, createTransactionMessage, generateKeyPairSigner,
  lamports, pipe, setTransactionMessageFeePayerSigner, signTransactionMessageWithSigners,
} from '@solana/kit';
import { FailedTransactionMetadata, LiteSVM } from 'litesvm';
import { matchStakeCaps } from './pilot/aura-stake-match.js';

const svm = new LiteSVM().withSigverify(true);
const [program, fillProgram, payer] = await Promise.all(Array.from({ length: 3 }, () => generateKeyPairSigner()));
svm.addProgram(program.address, readFileSync(new URL('./build/aura-match.so', import.meta.url)));
svm.addProgram(fillProgram.address, readFileSync(new URL('./build/aura-order-fill.so', import.meta.url)));
svm.airdrop(payer.address, lamports(10_000_000n));

async function send(target, ...words) {
  const data = Buffer.alloc(words.length * 8);
  words.forEach((word, index) => data.writeBigUInt64LE(word, index * 8));
  const tx = await pipe(createTransactionMessage({ version: 0 }),
    message => setTransactionMessageFeePayerSigner(payer, message),
    message => svm.setTransactionMessageLifetimeUsingLatestBlockhash(message),
    message => appendTransactionMessageInstructions([{ programAddress: target.address, accounts: [], data }], message),
    signTransactionMessageWithSigners);
  const result = svm.sendTransaction(tx);
  svm.expireBlockhash();
  return result;
}

async function check(pot, yesCap, noCap) {
  const expected = matchStakeCaps(pot, yesCap, noCap);
  const feasible = pot >= 2n && yesCap > 0n && noCap > 0n && yesCap + noCap >= pot;
  assert.equal(Boolean(expected), feasible);
  const result = await send(program, pot, yesCap, noCap);
  assert.equal(result instanceof FailedTransactionMetadata, !feasible, 'The certified quote disagreed on crossing.');
  if (!expected) return;
  const bytes = Buffer.from(result.returnData().data());
  assert.equal(bytes.length, 16);
  assert.deepEqual({ yes: bytes.readBigUInt64LE(), no: bytes.readBigUInt64LE(8) }, expected);
  assert.equal(expected.yes + expected.no, pot);
  assert.ok(expected.yes > 0n && expected.no > 0n && expected.yes <= yesCap && expected.no <= noCap);
}

for (let pot = 0n; pot < 10n; pot += 1n) {
  for (let yes = 0n; yes < 7n; yes += 1n) {
    for (let no = 0n; no < 7n; no += 1n) await check(pot, yes, no);
  }
}
const max = (1n << 64n) - 1n;
for (const inputs of [[max, max, max], [max, max - 1n, 1n], [max, 1n, max - 1n], [max, max - 2n, 1n]]) {
  await check(...inputs);
}
assert.ok(await send(program, 1n, 1n) instanceof FailedTransactionMetadata);
console.log('Certified sBPF and JavaScript matched on 490 small cases and four u64 boundary cases.');

async function checkOrderFill(payout, yesRemaining, yesPrice, noRemaining, noPrice) {
  const shares = yesRemaining < noRemaining ? yesRemaining : noRemaining;
  const feasible = shares > 0n && yesPrice > 0n && noPrice > 0n &&
    yesPrice + noPrice === payout && shares * payout <= max;
  const result = await send(fillProgram, payout, yesRemaining, yesPrice, noRemaining, noPrice);
  assert.equal(result instanceof FailedTransactionMetadata, !feasible, 'The certified fill disagreed on exact-price crossing.');
  if (!feasible) return;
  const bytes = Buffer.from(result.returnData().data());
  assert.equal(bytes.length, 24);
  assert.equal(bytes.readBigUInt64LE(0), shares);
  assert.equal(bytes.readBigUInt64LE(8), shares * yesPrice);
  assert.equal(bytes.readBigUInt64LE(16), shares * noPrice);
}

for (let yesShares = 0n; yesShares < 4n; yesShares += 1n) {
  for (let noShares = 0n; noShares < 4n; noShares += 1n) {
    for (let yesPrice = 0n; yesPrice <= 5n; yesPrice += 1n) {
      for (let noPrice = 0n; noPrice <= 5n; noPrice += 1n) {
        await checkOrderFill(5n, yesShares, yesPrice, noShares, noPrice);
      }
    }
  }
}
for (const inputs of [
  [max, 1n, max - 1n, 1n, 1n],
  [max, 2n, max - 1n, 2n, 1n],
  [max, 1n, max, 1n, max],
  [3n, max / 3n, 1n, max, 2n],
  [3n, max / 3n + 1n, 1n, max, 2n],
]) await checkOrderFill(...inputs);
assert.ok(await send(fillProgram, 1000n, 1n, 650n, 1n) instanceof FailedTransactionMetadata);
console.log('Certified order fills matched 576 price and quantity cases and five u64 boundaries.');
