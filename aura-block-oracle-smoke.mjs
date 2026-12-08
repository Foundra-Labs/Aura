import assert from 'node:assert/strict';
import { readFile } from 'node:fs/promises';
import {
  AccountRole, appendTransactionMessageInstructions, createTransactionMessage, generateKeyPairSigner,
  lamports, pipe, setTransactionMessageFeePayerSigner, signTransactionMessageWithSigners,
} from '@solana/kit';
import { FailedTransactionMetadata, LiteSVM } from 'litesvm';
import { readMarketExampleFixture } from './aura-market-example-fixture.mjs';
import { verifyMarketExample } from './verify-aura-market-example.mjs';

const svm = new LiteSVM().withSigverify(true);
const [oracle, payer] = await Promise.all([generateKeyPairSigner(), generateKeyPairSigner()]);
svm.addProgram(oracle.address, await readFile(new URL('./build/aura-block-oracle.so', import.meta.url)));
svm.airdrop(payer.address, lamports(10_000_000n));

function encode(words) {
  const data = Buffer.alloc(words.length * 8);
  words.forEach((word, index) => data.writeBigUInt64LE(word, index * 8));
  return data;
}

async function send(data, accounts = []) {
  const transaction = await pipe(createTransactionMessage({ version: 0 }),
    message => setTransactionMessageFeePayerSigner(payer, message),
    message => svm.setTransactionMessageLifetimeUsingLatestBlockhash(message),
    message => appendTransactionMessageInstructions([{ programAddress: oracle.address, accounts, data }], message),
    signTransactionMessageWithSigners);
  const result = svm.sendTransaction(transaction);
  svm.expireBlockhash();
  return result;
}

async function check(label, words, expected) {
  const result = await send(encode(words));
  assert.equal(result instanceof FailedTransactionMetadata, expected === null, label);
  if (expected === null) return;
  const output = Buffer.from(result.returnData().data());
  assert.equal(output.length, 8, label);
  assert.equal(output.readBigUInt64LE(), expected, label);
}

const max = (1n << 64n) - 1n;
const cases = [
  ['threshold equality at the first slot', [100n, 163n, 100n, 99n, 15n, 15n], 1n],
  ['below threshold at the last slot', [100n, 163n, 163n, 99n, 15n, 16n], 2n],
  ['zero threshold and an empty block', [100n, 163n, 100n, 99n, 0n, 0n], 1n],
  ['full window at the u64 boundary', [max - 63n, max, max, max - 64n, max, max], 1n],
  ['window does not fit through the u64 boundary', [max - 62n, max, max, 0n, 15n, 15n], null],
  ['finalized slot precedes cutoff', [100n, 99n, 100n, 99n, 15n, 15n], null],
  ['finalized window has a slot left', [100n, 162n, 100n, 99n, 15n, 15n], null],
  ['zero cutoff', [0n, 163n, 0n, 0n, 15n, 15n], null],
  ['block precedes cutoff', [100n, 163n, 99n, 98n, 15n, 15n], null],
  ['block follows the inclusive window', [100n, 164n, 164n, 99n, 15n, 15n], null],
  ['parent is inside the window', [100n, 163n, 101n, 100n, 15n, 15n], null],
];
for (const [label, words, expected] of cases) await check(label, words, expected);

const validInput = encode(cases[0][1]);
assert.ok(await send(validInput.subarray(0, 40)) instanceof FailedTransactionMetadata);
assert.ok(await send(Buffer.concat([validInput, Buffer.alloc(8)])) instanceof FailedTransactionMetadata);
assert.ok(await send(validInput, [{ address: payer.address, role: AccountRole.READONLY }]) instanceof FailedTransactionMetadata);

const replay = await readMarketExampleFixture();
const { record, source } = await verifyMarketExample(replay);
replay.verifyConsumed();
assert.equal(source.bounds[0], '15');
assert.equal(record.payout.yesAmount, 400_000n);
await check('captured devnet market example', [source.cutoff, source.windowEnd, source.blockSlot,
  source.parentSlot, source.bounds[0]].map(BigInt).concat(1n), 1n);
console.log('Certified block oracle passed 11 window and threshold cases, 3 ABI rejections, and the captured devnet example.');
