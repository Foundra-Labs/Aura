import assert from 'node:assert/strict';
import { spawnSync } from 'node:child_process';
import { createHash } from 'node:crypto';
import { mkdtemp, readFile, rm, writeFile } from 'node:fs/promises';
import { tmpdir } from 'node:os';
import { join } from 'node:path';
import { fileURLToPath } from 'node:url';
import {
  AccountRole, appendTransactionMessageInstructions, createTransactionMessage, generateKeyPairSigner,
  lamports, pipe, setTransactionMessageFeePayerSigner, signTransactionMessageWithSigners,
} from '@solana/kit';
import { FailedTransactionMetadata, LiteSVM } from 'litesvm';
import { readMarketExampleFixture } from './aura-market-example-fixture.mjs';
import { marketTerms, templates } from './pilot/aura-market-catalog.js';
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

const fixturePath = fileURLToPath(new URL('./fixtures/aura-block-530790013.json', import.meta.url));
const fixture = JSON.parse(await readFile(fixturePath, 'utf8'));
const publisher = fileURLToPath(new URL('./.lake/build/bin/aura-block-publisher', import.meta.url));
const proof = JSON.parse(await readFile(new URL('./pilot/oracle/rehearsal-proof.json', import.meta.url), 'utf8'));
const cutoff = 530790013;
const recordFor = (capture, method) => capture.records.find(record => record.method === method);
const finalized = recordFor(fixture, 'getSlot').result;
const slot = recordFor(fixture, 'getBlocks').result[0];
const block = recordFor(fixture, 'getBlock').result;
const digest = document => createHash('sha256').update(document).digest('hex');
const recordedEvidence = Buffer.from(proof.evidence, 'base64').toString('utf8');
const recordedTerms = Buffer.from(proof.terms, 'base64').toString('utf8');
const yesDigest = 'b1db5a3ea148c246f193f05decc2f918b0ee4a2cb2471bddc7c5fed1c5fb9b25';
const noDigest = '0422243d4d30777d46b6a64372270e28fb85c9272f34ee28d9cb688c013be482';
assert.equal(fixture.records.length, 4);
assert.equal(slot, cutoff);
assert.equal(block.signatures.length, 13);
assert.equal(yesDigest, proof.rehearsal.evidenceSha256);

function runPublisher(terms, observations) {
  const result = spawnSync(publisher, [terms, String(cutoff), '--fixture', observations],
    { env: {}, stdio: ['ignore', 'pipe', 'pipe'], encoding: 'utf8', timeout: 5000 });
  assert.ifError(result.error);
  return result;
}

const temporary = await mkdtemp(join(tmpdir(), 'aura-block-conformance-'));
try {
  const termsPath = join(temporary, 'terms.json');
  for (const [minimum, verdict, terms, expectedDigest] of [
    [1, 'yes', recordedTerms, yesDigest],
    [14, 'no', marketTerms(templates[0], '', '14'), noDigest],
  ]) {
    await writeFile(termsPath, terms);
    const result = runPublisher(termsPath, fixturePath);
    assert.equal(result.status, 0, result.stderr);
    const observation = JSON.parse(result.stdout);
    const expected = JSON.stringify({ ...JSON.parse(recordedEvidence), minimumTransactions: minimum, verdict });
    if (minimum === 1) assert.equal(expected, recordedEvidence);
    assert.deepEqual(observation, { document: expected, evidenceSha256: expectedDigest, termsSha256: digest(terms),
      slot: cutoff, count: 13, verdict });
    assert.equal(digest(observation.document), expectedDigest);
    await check(`native block ${slot} at threshold ${minimum}`,
      [cutoff, finalized, slot, block.parentSlot, block.signatures.length, minimum].map(BigInt),
      verdict === 'yes' ? 1n : 2n);
  }

  await writeFile(termsPath, recordedTerms);
  const alteredPath = join(temporary, 'altered.json');
  for (const [alter, rejection] of [
    [capture => { capture.records = capture.records.filter(record => record.method !== 'getBlocks'); },
      /Expected exactly one fixture result for getBlocks/],
    [capture => { recordFor(capture, 'getBlock').result.parentSlot = cutoff; }, /parent before cutoff/],
    [capture => {
      const { signatures } = recordFor(capture, 'getBlock').result;
      signatures.push(signatures[0]);
    }, /first signatures/],
  ]) {
    const altered = structuredClone(fixture);
    alter(altered);
    await writeFile(alteredPath, JSON.stringify(altered));
    const result = runPublisher(termsPath, alteredPath);
    assert.equal(result.status, 1);
    assert.equal(result.stdout, '');
    assert.match(result.stderr, rejection);
  }
  await check('rehearsal source parent inside the observation window',
    [cutoff, finalized, slot, cutoff, block.signatures.length, 1].map(BigInt), null);

  const reordered = structuredClone(fixture);
  recordFor(reordered, 'getBlock').result.signatures.reverse();
  await writeFile(alteredPath, JSON.stringify(reordered));
  const changed = runPublisher(termsPath, alteredPath);
  assert.equal(changed.status, 0, changed.stderr);
  const alternate = JSON.parse(changed.stdout);
  assert.equal(alternate.verdict, 'yes');
  assert.equal(alternate.count, 13);
  assert.equal(digest(alternate.document), alternate.evidenceSha256);
  assert.notEqual(alternate.evidenceSha256, yesDigest, 'A reordered signature list must fail the pinned digest check.');
} finally {
  await rm(temporary, { recursive: true, force: true });
}
console.log('Offline block 530790013 conformance passed for Yes, No, and malformed or reordered source evidence.');
