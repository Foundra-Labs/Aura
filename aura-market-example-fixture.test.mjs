import assert from 'node:assert/strict';
import { mkdtemp, readFile, rm, writeFile } from 'node:fs/promises';
import { tmpdir } from 'node:os';
import { join } from 'node:path';
import { test } from 'node:test';
import { readMarketExampleFixture } from './aura-market-example-fixture.mjs';
import { PROOF_MARKET_PROGRAM } from './pilot/aura-market-deployment.js';
import { verifyMarketExample } from './verify-aura-market-example.mjs';

const fixture = new URL('./fixtures/aura-market-example-devnet.json', import.meta.url);

test('the pinned fixture replays the complete settlement with fetch disabled', async t => {
  const fetch = t.mock.method(globalThis, 'fetch', () => assert.fail('Offline replay attempted to fetch.'));
  const replay = await readMarketExampleFixture();
  const { record, source } = await verifyMarketExample(replay);
  replay.verifyConsumed();
  assert.equal(fetch.mock.callCount(), 0);
  assert.equal(source.blockSlot, '530292566');
  assert.deepEqual(source.bounds, ['15', '15']);
  assert.equal(record.payout.yesAmount, 400000n);
  assert.equal(record.payout.noAmount, 0n);
});

test('the release pin rejects changes to the fixture bytes', async () => {
  const directory = await mkdtemp(join(tmpdir(), 'aura-devnet-fixture-'));
  try {
    const changed = join(directory, 'example.json');
    await writeFile(changed, Buffer.concat([await readFile(fixture), Buffer.from('\n')]));
    await assert.rejects(readMarketExampleFixture(changed), /SHA-256 differs from the release pin/);
  } finally {
    await rm(directory, { recursive: true, force: true });
  }
});

test('an offline observation retains a u64 and can only be consumed once', async () => {
  const replay = await readMarketExampleFixture();
  const options = { encoding: 'base64', commitment: 'finalized' };
  const { value } = await replay.rpc.getAccountInfo(PROOF_MARKET_PROGRAM, options).send();
  assert.equal(value.rentEpoch, 18446744073709551615n);
  await assert.rejects(replay.rpc.getAccountInfo(PROOF_MARKET_PROGRAM, options).send(), /response absent/);
  assert.throws(replay.verifyConsumed, /unused RPC responses/);
});
