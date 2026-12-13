import assert from 'node:assert/strict';
import { mkdtemp, readFile, rm, writeFile } from 'node:fs/promises';
import { tmpdir } from 'node:os';
import { join } from 'node:path';
import { test } from 'node:test';
import * as sdk from '@solana/kit';
import { readMarketExampleFixture } from './aura-market-example-fixture.mjs';
import { readAuraProofMarket } from './aura-proof-market-client.mjs';
import { verifyAuraProgram } from './aura-proof-market-codec.mjs';
import { PROOF_MARKET_BINARY_SHA256, PROOF_MARKET_PROGRAM } from './pilot/aura-market-deployment.js';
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

test('the release verifier requires the loader-derived ProgramData address', async () => {
  const { rpc } = await readMarketExampleFixture();
  const { value } = await rpc.getAccountInfo(PROOF_MARKET_PROGRAM, { encoding: 'base64', commitment: 'finalized' }).send();
  const wrongAddress = Buffer.from(value.data[0], 'base64');
  wrongAddress.set(sdk.getAddressEncoder().encode(PROOF_MARKET_PROGRAM), 4);
  const getAccount = async key => {
    assert.equal(key, PROOF_MARKET_PROGRAM, 'Only the program account should be read.');
    return { ...value, data: [wrongAddress.toString('base64'), 'base64'] };
  };
  await assert.rejects(verifyAuraProgram(sdk, PROOF_MARKET_PROGRAM, getAccount, PROOF_MARKET_BINARY_SHA256),
    /Unexpected Aura program account/);
});

test('the client requires an account snapshot that reaches the recorded settlement slot', async () => {
  const { rpc } = await readMarketExampleFixture();
  const { market, finalSlot } = JSON.parse(await readFile(new URL('./pilot/aura-market-example.json', import.meta.url), 'utf8'));
  const { value } = await rpc.getAccountInfo(market, { commitment: 'finalized', encoding: 'base64' }).send();
  const atSlot = slot => ({ getAccountInfo: () => ({ send: async () => ({ context: { slot }, value }) }) });
  const slot = BigInt(finalSlot);
  await assert.rejects(readAuraProofMarket(atSlot(slot - 1n), PROOF_MARKET_PROGRAM, market), /postdates the account snapshot/);
  assert.equal((await readAuraProofMarket(atSlot(slot), PROOF_MARKET_PROGRAM, market)).finalSlot, slot);
});
