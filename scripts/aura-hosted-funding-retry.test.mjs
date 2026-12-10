import assert from 'node:assert/strict';
import { test } from 'node:test';
import { waitForExpiredFunding, withExpiredFundingRetry } from './aura-hosted-funding-retry.mjs';

const devnet = 'EtWTRABZaYq6iMfeYKouRu166VU2xqa1wcaWoxPkrZBG';
const original = Object.freeze({
  market: '63eUMBsEtCwzAXeyqRuP9362g1udchHg6MXS2pBGnnaY',
  signature: '4JkupSU9MYzAjmbe7gH2AfnwD5JtJUiHEAiF2gbQfVp8L6jGurLT9Gok3XrBaB9LXnXDJHGWrNozRA1RifHAaDWD',
  blockhash: 'CqVHsrctPc3uvwcB1UbwHhjMVRGpkKEQ5BLKc4FPpSav',
  expiresAtBlockHeight: 100n,
  retireAfterBlockHeight: 150n,
});

function fixture({ heights = [151n], invalid = {}, unavailable, genesis = devnet, deadline = 10_000 } = {}) {
  const observations = [];
  const sleeps = [];
  let time = 0;
  let epochReads = 0;
  let anchor;

  const read = (method, respond) => (...params) => ({
    send: async () => {
      observations.push({ method, height: anchor?.blockHeight });
      if (method === unavailable) throw new Error('Fixture RPC unavailable');
      return respond(...params);
    },
  });
  const context = value => ({ context: { slot: anchor.absoluteSlot }, value });
  function anchored(options) {
    assert.equal(options.commitment, 'finalized');
    assert.equal(options.minContextSlot, anchor.absoluteSlot);
  }

  const rpc = {
    getGenesisHash: read('getGenesisHash', () => genesis),
    getEpochInfo: read('getEpochInfo', options => {
      assert.equal(options.commitment, 'finalized');
      const blockHeight = heights[Math.min(epochReads++, heights.length - 1)];
      anchor = { blockHeight, absoluteSlot: 500n + blockHeight };
      return anchor;
    }),
    getTransaction: read('getTransaction', (signature, options) => {
      assert.equal(signature, original.signature);
      assert.equal(options.commitment, 'finalized');
      assert.equal(options.encoding, 'json');
      assert.equal(options.maxSupportedTransactionVersion, 0);
      return invalid.transaction ?? null;
    }),
    getSignatureStatuses: read('getSignatureStatuses', (signatures, options) => {
      assert.deepEqual(signatures, [original.signature]);
      assert.equal(options.searchTransactionHistory, true);
      return invalid.statuses?.(anchor) ?? context([null]);
    }),
    getAccountInfo: read('getAccountInfo', (market, options) => {
      assert.equal(market, original.market);
      assert.equal(options.encoding, 'base64');
      anchored(options);
      return invalid.account?.(anchor) ?? context(null);
    }),
    isBlockhashValid: read('isBlockhashValid', (blockhash, options) => {
      assert.equal(blockhash, original.blockhash);
      anchored(options);
      return invalid.validity?.(anchor) ?? context(false);
    }),
    getSignaturesForAddress: read('getSignaturesForAddress', (market, options) => {
      assert.equal(market, original.market);
      anchored(options);
      return invalid.history ?? [];
    }),
  };

  const timing = {
    deadline,
    now: () => time,
    sleep: async milliseconds => {
      assert.ok(milliseconds > 0 && milliseconds <= 2_000);
      sleeps.push(milliseconds);
      time += milliseconds;
      assert.ok(time <= deadline);
    },
  };
  return { rpc, timing, observations, sleeps };
}

function retry({ rpc, timing }, { firstError = new Error('Original candidate pending'), secondError, recognized = true } = {}) {
  const events = [];
  const result = withExpiredFundingRetry({
    async attempt(number) {
      events.push(['attempt', number]);
      if (number === 1) throw firstError;
      if (secondError) throw secondError;
      return 'fresh offer';
    },
    getExpiredCandidate(error) {
      events.push(['candidate', error]);
      return recognized ? original : undefined;
    },
    async waitForExpiredFunding(candidate) {
      events.push(['retire', candidate]);
      return waitForExpiredFunding(rpc, candidate, timing);
    },
    async onReplacement(candidate, finalizedSlot) {
      events.push(['replace', candidate, finalizedSlot]);
    },
  });
  return { result, events, firstError };
}

test('a near-expiry invite at height 70 remains pending through signed expiry and a newer conservative bound', async () => {
  const run = fixture({ heights: [70n, 100n, 101n, 150n, 151n] });
  const { result, events, firstError } = retry(run);
  assert.equal(await result, 'fresh offer');
  assert.deepEqual(run.sleeps, [2_000, 2_000, 2_000, 2_000]);
  const absenceReads = run.observations.filter(({ method }) => !['getGenesisHash', 'getEpochInfo'].includes(method));
  assert.equal(absenceReads.length, 5);
  assert.ok(absenceReads.every(({ height }) => height === 151n));
  assert.deepEqual(events, [['attempt', 1], ['candidate', firstError], ['retire', original],
    ['replace', original, 651n], ['attempt', 2]]);
});

test('a deadline while neither bound is retired leaves the old candidate pending', async () => {
  const run = fixture({ heights: [70n, 100n], deadline: 2_500 });
  const { result, events } = retry(run);
  await assert.rejects(result);
  assert.deepEqual(run.sleeps, [2_000, 500]);
  assert.ok(run.observations.every(({ method }) => ['getGenesisHash', 'getEpochInfo'].includes(method)));
  assert.deepEqual(events.filter(([event]) => event === 'attempt'), [['attempt', 1]]);
  assert.ok(!events.some(([event]) => event === 'replace'));
});

const stale = value => anchor => ({ context: { slot: anchor.absoluteSlot - 1n }, value });
const anchored = value => anchor => ({ context: { slot: anchor.absoluteSlot }, value });
for (const [name, invalid] of [
  ['stale signature status', { statuses: stale([null]) }],
  ['stale PDA account context', { account: stale(null) }],
  ['stale exact-blockhash context', { validity: stale(false) }],
  ['known finalized transaction', { transaction: { slot: 620n } }],
  ['known PDA account', { account: anchored({ owner: '8rQqhuYky5d6TmY76t3GqoTPJ92z553ba9pZZvU5aM7d' }) }],
  ['known unfinalized signature status', { statuses: anchored([{ confirmationStatus: 'processed', slot: 640n }]) }],
  ['known PDA signature history', { history: [{ signature: original.signature }] }],
  ['still-valid exact blockhash', { validity: anchored(true) }],
]) {
  test(`${name} blocks replacement despite finalized height past both bounds`, async () => {
    const { result, events } = retry(fixture({ invalid }));
    await assert.rejects(result);
    assert.deepEqual(events.filter(([event]) => event === 'attempt'), [['attempt', 1]]);
    assert.ok(!events.some(([event]) => event === 'replace'));
  });
}

test('unavailable finalized history leaves the prior funding result ambiguous', async () => {
  const { result, events } = retry(fixture({ unavailable: 'getTransaction' }));
  await assert.rejects(result);
  assert.deepEqual(events.filter(([event]) => event === 'attempt'), [['attempt', 1]]);
  assert.ok(!events.some(([event]) => event === 'replace'));
});

test('an error without a recorded funding candidate cannot trigger replacement', async () => {
  const run = fixture();
  const { result, events, firstError } = retry(run, { recognized: false });
  await assert.rejects(result, error => error === firstError);
  assert.deepEqual(events, [['attempt', 1], ['candidate', firstError]]);
  assert.deepEqual(run.observations, []);
});

test('a valid retirement permits one fresh attempt even if that attempt also expires', async () => {
  const secondError = new Error('Fresh candidate also expired');
  const { result, events } = retry(fixture(), { secondError });
  await assert.rejects(result, error => error === secondError);
  assert.deepEqual(events.filter(([event]) => event === 'attempt'), [['attempt', 1], ['attempt', 2]]);
  assert.equal(events.filter(([event]) => event === 'replace').length, 1);
  assert.equal(events.filter(([event]) => event === 'candidate').length, 1);
});

test('a non-devnet endpoint is refused before checking expiry', async () => {
  const run = fixture({ genesis: 'other network' });
  await assert.rejects(waitForExpiredFunding(run.rpc, original, run.timing));
  assert.deepEqual(run.observations.map(({ method }) => method), ['getGenesisHash']);
});
