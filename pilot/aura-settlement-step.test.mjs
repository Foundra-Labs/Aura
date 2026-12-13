import assert from 'node:assert/strict';
import test from 'node:test';
import { quoteSettlementStep } from './aura-settlement-step.mjs';

const market = 'test-market';
const payer = 'independent-relayer';
const record = { reportBy: 500n, reports: [], quorum: null, payout: null, yesStake: 30_000n, noStake: 70_000n };

function client(snapshot) {
  // Expose only read operations so any signing or submission causes a test failure.
  return {
    async exportRecord(key) {
      assert.equal(key, market);
      return { market, finalizedSlot: 500, account: { lamports: 1_542_099 }, record, ...snapshot };
    },
    async quoteCloseCosts(value, key) {
      assert.equal(value, record);
      assert.equal(key, payer);
      return { feePayer: key, requiredSigners: [key], networkFeeLamports: '5000', rentExemptMinimumLamports: '1442000' };
    },
  };
}

test('a silent market quotes both full refunds, a separate fee, and the full retained balance', async () => {
  const result = await quoteSettlementStep(client(), market, payer);
  assert.equal(result.action, 'close-ready');
  assert.equal(result.outcome, 'no-quorum');
  assert.deepEqual(result.payoutLamports, { yes: '30000', no: '70000' });
  assert.deepEqual(result.closeQuote, {
    feePayer: payer, requiredSigners: [payer], networkFeeLamports: '5000',
    rentExemptMinimumLamports: '1442000', retainedAfterPayoutLamports: '1442099',
  });
});

test('waiting and settled markets do not request a fee quote', async () => {
  for (const [snapshot, expected] of [
    [{ finalizedSlot: 499 }, 'wait'],
    [{ record: { ...record, status: 'refunded-no-quorum', payout: { yesAmount: 30_000n, noAmount: 70_000n } } }, 'settled'],
  ]) {
    const rpc = client(snapshot);
    rpc.quoteCloseCosts = () => assert.fail('unexpected fee lookup');
    const result = await quoteSettlementStep(rpc, market, payer);
    assert.equal(result.action, expected);
    assert.equal(result.closeQuote, undefined);
  }
});

test('an underfunded or imprecise escrow balance fails the quote', async () => {
  for (const lamports of [99_999, null, Number.MAX_SAFE_INTEGER + 1]) {
    await assert.rejects(quoteSettlementStep(client({ account: { lamports } }), market, payer), /balance/);
  }
});
