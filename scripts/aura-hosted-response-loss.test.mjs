import assert from 'node:assert/strict';
import { test } from 'node:test';
import { getBase58Decoder } from '@solana/kit';
import { auraDevnetGenesis } from '../pilot/aura-published-feed.mjs';
import { waitForExpiredFunding, withExpiredFundingRetry } from './aura-hosted-funding-retry.mjs';
import { createSubmissionTracker } from './aura-hosted-run.mjs';

const base58 = getBase58Decoder();
const fixtureId = (byte, length = 32) => base58.decode(new Uint8Array(length).fill(byte));
const yesWallet = fixtureId(1);
const noWallet = fixtureId(2);
const original = {
  market: fixtureId(3), signature: fixtureId(4, 64), blockhash: fixtureId(5),
  expiresAtBlockHeight: 100n, retireAfterBlockHeight: 150n,
};
const replacement = {
  market: fixtureId(6), signature: fixtureId(7, 64), blockhash: fixtureId(8),
  expiresAtBlockHeight: 300n, retireAfterBlockHeight: 350n,
};
const originalFinalized = { confirmationStatus: 'finalized', slot: 799n, err: null };
const replacementFinalized = { confirmationStatus: 'finalized', slot: 801n, err: null };
const anchor = { blockHeight: 151n, absoluteSlot: 800n };
const anchored = { commitment: 'finalized', minContextSlot: anchor.absoluteSlot };
const context = value => ({ context: { slot: anchor.absoluteSlot }, value });

function replay(t, originalStatuses, { fundingSignature = original.signature } = {}) {
  t.mock.method(globalThis, 'fetch', () => assert.fail('The offline regression attempted network I/O.'));
  const events = [];
  const reads = [];
  const attempts = [];
  const submissions = [];
  const retirements = [];
  let elapsed = 0;
  let statusIndex = 0;
  const read = (name, respond) => (...args) => ({
    async send() {
      reads.push(name);
      return respond(...args);
    },
  });
  const rpc = {
    getSignatureStatuses: read('status', (signatures, options) => {
      assert.equal(options.searchTransactionHistory, true);
      if (signatures[0] === replacement.signature) {
        assert.deepEqual(signatures, [replacement.signature]);
        return context([replacementFinalized]);
      }
      assert.deepEqual(signatures, [fundingSignature]);
      const status = originalStatuses[Math.min(statusIndex++, originalStatuses.length - 1)];
      return context([status]);
    }),
    getBlockHeight: read('height', options => {
      assert.deepEqual(options, { commitment: 'finalized' });
      return anchor.blockHeight;
    }),
    getGenesisHash: read('genesis', () => auraDevnetGenesis),
    getEpochInfo: read('epoch', options => {
      assert.deepEqual(options, { commitment: 'finalized' });
      return anchor;
    }),
    getTransaction: read('transaction', (signature, options) => {
      assert.equal(signature, original.signature);
      assert.deepEqual(options, { commitment: 'finalized', encoding: 'json', maxSupportedTransactionVersion: 0 });
      return null;
    }),
    getAccountInfo: read('account', (market, options) => {
      assert.equal(market, original.market);
      assert.deepEqual(options, { ...anchored, encoding: 'base64' });
      return context(null);
    }),
    isBlockhashValid: read('blockhash', (blockhash, options) => {
      assert.equal(blockhash, original.blockhash);
      assert.deepEqual(options, anchored);
      return context(false);
    }),
    getSignaturesForAddress: read('history', (market, options) => {
      assert.equal(market, original.market);
      assert.deepEqual(options, { ...anchored, limit: 1 });
      return [];
    }),
  };
  const clock = { now: () => elapsed, sleep: async milliseconds => { elapsed += milliseconds; } };
  const tracker = createSubmissionTracker({ event: (step, details) => events.push({ step, ...details }) }, { readRpc: rpc, ...clock });
  let offer;
  const result = withExpiredFundingRetry({
    async attempt(number) {
      attempts.push(number);
      offer = number === 1 ? original : replacement;
      await tracker.onSigned({ ...offer, action: 'approve', wallet: yesWallet, feeLamports: 10_000n });
      return tracker.submit('fund', offer.market, noWallet, async () => {
        const signature = number === 1 ? fundingSignature : offer.signature;
        await tracker.onSigned({ ...offer, action: 'fund', wallet: noWallet, signature, feeLamports: 10_000n });
        submissions.push(signature);
        if (number === 1) throw new Error('The mocked hosted acknowledgement was lost.');
        return { signature };
      });
    },
    getExpiredCandidate: error => tracker.getExpiredCandidate(error, offer.market, yesWallet, noWallet),
    waitForExpiredFunding: candidate => waitForExpiredFunding(rpc, candidate, { deadline: elapsed + 10_000, ...clock }),
    onReplacement: (candidate, slot) => {
      assert.equal(reads.at(-1), 'history');
      retirements.push({ candidate, slot });
    },
  });
  return { result, events, reads, attempts, submissions, retirements };
}

test('an acknowledgement lost at expiry recovers the same signature when the final read finds it', async t => {
  const run = replay(t, [null, originalFinalized]);
  assert.deepEqual(await run.result, { response: undefined, signature: original.signature, slot: 799n });
  assert.deepEqual(run.attempts, [1]);
  assert.deepEqual(run.submissions, [original.signature]);
  assert.deepEqual(run.retirements, []);
  assert.deepEqual(run.reads, ['status', 'height', 'status']);
  assert.deepEqual(run.events.map(({ step }) => step), ['hosted-signed', 'hosted-signed', 'hosted-response-unknown', 'hosted-finalized']);
});

test('an unresolved confirmed signature stays pending after acknowledgement loss', async t => {
  const run = replay(t, [{ ...originalFinalized, confirmationStatus: 'confirmed' }]);
  await assert.rejects(run.result, /Keep the recorded signature for read-only reconciliation/);
  assert.deepEqual(run.attempts, [1]);
  assert.deepEqual(run.submissions, [original.signature]);
  assert.deepEqual(run.retirements, []);
  assert.ok(run.reads.length > 1 && run.reads.every(method => method === 'status'));
});

test('finalized expiry and anchored absence allow exactly one replacement', async t => {
  const run = replay(t, [null]);
  assert.deepEqual(await run.result, { response: { signature: replacement.signature }, signature: replacement.signature, slot: 801n });
  assert.deepEqual(run.attempts, [1, 2]);
  assert.deepEqual(run.submissions, [original.signature, replacement.signature]);
  assert.deepEqual(run.retirements, [{ candidate: original, slot: 800n }]);
  assert.deepEqual(run.reads, ['status', 'height', 'status', 'genesis', 'epoch', 'transaction', 'status', 'account', 'blockhash', 'history', 'status']);
});

test('a finalized failure is reported without replacing the submission', async t => {
  const run = replay(t, [{ ...originalFinalized, err: { InstructionError: [0, { Custom: 1 }] } }]);
  await assert.rejects(run.result, /The finalized transaction failed/);
  assert.deepEqual(run.attempts, [1]);
  assert.deepEqual(run.submissions, [original.signature]);
  assert.deepEqual(run.retirements, []);
  assert.deepEqual(run.reads, ['status']);
});

test('expiry does not authorize a replacement when approval and funding IDs differ', async t => {
  const fundingSignature = fixtureId(9, 64);
  const run = replay(t, [null], { fundingSignature });
  await assert.rejects(run.result, { name: 'UnobservedExpiredTransaction', signature: fundingSignature });
  assert.deepEqual(run.attempts, [1]);
  assert.deepEqual(run.submissions, [fundingSignature]);
  assert.deepEqual(run.retirements, []);
  assert.deepEqual(run.reads, ['status', 'height', 'status']);
});
