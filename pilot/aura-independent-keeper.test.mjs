import assert from 'node:assert/strict';
import { readFileSync } from 'node:fs';
import test from 'node:test';
import * as sdk from '@solana/kit';
import { FailedTransactionMetadata, LiteSVM } from 'litesvm';
import { prepareAuraIndependentMarket, fundAuraIndependentMarket } from '../aura-independent-client.mjs';
import { DEVNET_GENESIS } from './direct-chain.js';
import { runIndependentKeeper } from './aura-independent-keeper.mjs';

const elf = readFileSync(new URL('../build/aura-independent-market.so', import.meta.url));
const [programKey, yes, no, payer, ...others] = await Promise.all(Array.from({ length: 11 }, (_, i) =>
  sdk.createKeyPairSignerFromPrivateKeyBytes(new Uint8Array(32).fill(i + 21))));
const program = programKey.address;
const loader = 'BPFLoaderUpgradeab1e11111111111111111111111';
const encoder = sdk.getAddressEncoder();
const [programData] = await sdk.getProgramDerivedAddress({ programAddress: loader, seeds: [encoder.encode(program)] });

async function fixture() {
  const bank = new LiteSVM().withSigverify(true);
  bank.warpToSlot(1n);
  bank.addProgram(program, elf);
  for (const key of [yes, no, payer]) bank.airdrop(key.address, sdk.lamports(100_000_000n));
  const walletReserve = bank.minimumBalanceForRentExemption(0n);
  const market = await prepareAuraIndependentMarket({
    program, yesWallet: yes.address, noWallet: no.address, yesStake: 120_000n, noStake: 280_000n, walletReserve,
    publishers: others.slice(1, 4).map(key => key.address), reviewers: others.slice(4).map(key => key.address),
    acceptBy: 5n, cutoff: 10n, reportBy: 20n, challengeBy: 30n, resolveBy: 40n,
    termsDocument: 'Was the synthetic reading positive?', nonce: new Uint8Array(32).fill(1),
  });
  const fund = fundAuraIndependentMarket(market, bank.minimumBalanceForRentExemption(952n));
  const tx = await sdk.pipe(sdk.createTransactionMessage({ version: 0 }),
    m => sdk.setTransactionMessageFeePayerSigner(payer, m),
    m => bank.setTransactionMessageLifetimeUsingLatestBlockhash(m),
    m => sdk.appendTransactionMessageInstruction(fund, m),
    m => sdk.addSignersToTransactionMessage([yes, no], m),
    sdk.signTransactionMessageWithSigners);
  assert.ok(!(bank.sendTransaction(tx) instanceof FailedTransactionMetadata));
  bank.warpToSlot(19n);
  const head = Buffer.alloc(36), body = Buffer.concat([Buffer.alloc(45), elf]);
  head.writeUInt32LE(2);
  head.set(encoder.encode(programData), 4);
  body.writeUInt32LE(3);
  const sends = [], events = [];
  const behavior = {};
  async function request(method, [key, config]) {
    switch (method) {
      case 'getGenesisHash': return behavior.genesis ?? DEVNET_GENESIS;
      case 'getAccountInfo': {
        assert.equal(config.commitment, 'finalized');
        const slot = Number(bank.getClock().slot);
        assert.ok(slot >= config.minContextSlot);
        const bytes = key === program ? head : key === programData ? body : bank.getAccount(key).data;
        return { context: { slot }, value: { executable: key === program,
          owner: key === market.market ? program : loader, data: [Buffer.from(bytes).toString('base64'), 'base64'] } };
      }
      case 'getLatestBlockhash': return { value: { blockhash: bank.latestBlockhash(), lastValidBlockHeight: 10000 } };
      case 'getFeeForMessage': return { value: 5000 };
      case 'sendTransaction': {
        assert.equal(config.skipPreflight, false);
        const signed = sdk.getTransactionDecoder().decode(Buffer.from(key, 'base64'));
        assert.deepEqual(Object.keys(signed.signatures), [payer.address]);
        sends.push(signed);
        if (behavior.failAt === sends.length) throw new Error('Synthetic send failure');
        if (!behavior.drop) {
          const result = bank.sendTransaction(signed);
          assert.ok(!(result instanceof FailedTransactionMetadata), result.toString());
        }
        return sdk.getSignatureFromTransaction(signed);
      }
      default: assert.fail(method);
    }
  }
  const run = options => runIndependentKeeper({ program, market: market.market, maxFee: 5000,
    request, pause: async () => {}, emit: event => events.push(event), ...options });
  return { bank, sends, events, run, behavior, body };
}

test('read-only keeper plans without signing and one watch pass finalizes then pays twice separately', async () => {
  const { bank, sends, events, run } = await fixture();
  assert.equal((await run()).action, 'wait');
  await run({ watch: true, pause: async () => bank.warpToSlot(20n) }).then(plan =>
    assert.deepEqual(plan.pending, ['finalize']));
  assert.equal(sends.length, 0);
  assert.equal((await run({ payer })).action, 'settled');
  assert.deepEqual(events.map(e => e.action), ['finalize', 'yes', 'no']);
  assert.ok(events.every(e => e.signature));
  assert.equal((await run({ payer })).action, 'settled');
  assert.equal(sends.length, 3);
});

test('a failed release leaves the other independent and the next run skips the paid side', async () => {
  const { bank, events, behavior, run } = await fixture();
  bank.warpToSlot(20n);
  behavior.failAt = 2;
  await assert.rejects(run({ payer, watch: true }), /Unconfirmed actions: yes/);
  assert.ok(events[1].error && events[2].signature);
  assert.deepEqual((await run()).pending, ['yes']);
  assert.equal((await run({ payer })).action, 'settled');
  assert.deepEqual(events.map(e => e.action), ['finalize', 'yes', 'no', 'yes']);
});

test('wrong genesis, fee above cap, or a changed binary cannot trigger a send', async () => {
  const { bank, sends, events, behavior, body, run } = await fixture();
  bank.warpToSlot(20n);
  behavior.genesis = 'wrong';
  await assert.rejects(run({ payer }), /devnet required/);
  delete behavior.genesis;
  await assert.rejects(run({ payer, maxFee: 4999 }), /Unconfirmed actions/);
  assert.match(events[0].error, /over cap/);
  body[100] ^= 1;
  await assert.rejects(run({ payer }), /differs/);
  assert.equal(sends.length, 0);
});

test('an RPC signature without a finalized state change cannot start releases or repeated fee spending', async () => {
  const { bank, sends, behavior, run } = await fixture();
  bank.warpToSlot(20n);
  behavior.drop = true;
  await assert.rejects(run({ payer, watch: true }), /Unconfirmed actions: finalize/);
  assert.equal(sends.length, 1);
});
