// Paired, deterministic local experiment. These public test keys never leave LiteSVM.
import assert from 'node:assert/strict';
import { createHash } from 'node:crypto';
import { readFileSync } from 'node:fs';
import * as sdk from '@solana/kit';
import { getTransferSolInstruction } from '@solana-program/system';
import { FailedTransactionMetadata, LiteSVM } from 'litesvm';
import {
  AURA_CHALLENGE_MARKET_SIZE, challengeAuraProofMarket, closeAuraProofMarket, decodeAuraProofMarket,
  fundAuraProofMarket, prepareAuraProofMarket, reportAuraProofMarket, reviewAuraProofMarket,
} from '../../aura-proof-market-client.mjs';
import {
  AURA_INDEPENDENT_MARKET_SIZE, decodeAuraIndependentMarket, finalizeAuraIndependentMarket,
  fundAuraIndependentMarket, prepareAuraIndependentMarket, releaseAuraIndependentMarket,
} from '../../aura-independent-client.mjs';

function binary(name, digest) {
  const elf = readFileSync(new URL('../../build/aura-' + name + '-market.so', import.meta.url));
  assert.equal(createHash('sha256').update(elf).digest('hex'), digest);
  return elf;
}
const v4 = binary('challenge', '2c1762c6dca9fe862792a9acb48c26eff6e86936045293adfce8ddf4d169a238');
const v5 = binary('independent', '1a90c756c404378d0b2904884770197e776a91b1c5b28aac5470f948863a2260');
const [oldProgram, newProgram, yes, no, payer, sink, ...panel] = await Promise.all(
  Array.from({ length: 12 }, (_, i) => sdk.createKeyPairSignerFromPrivateKeyBytes(new Uint8Array(32).fill(i + 1))));
const [publishers, reviewers] = [panel.slice(0, 3), panel.slice(3)];
const rent = size => new LiteSVM().minimumBalanceForRentExemption(BigInt(size));
const R = rent(0), rent4 = rent(AURA_CHALLENGE_MARKET_SIZE), rent5 = rent(AURA_INDEPENDENT_MARKET_SIZE);
const resolveBy = 40n;
const terms = {
  yesWallet: yes.address, noWallet: no.address, acceptBy: 5n, cutoff: 10n, reportBy: 20n,
  challengeBy: 30n, resolveBy, termsDocument: 'Was the synthetic reading positive?',
  publishers: publishers.map(k => k.address), reviewers: reviewers.map(k => k.address),
};

async function pair(yesStake, noStake) {
  // Choose one deterministic nonce with the required address bump for both versions.
  for (let i = 1; i <= 255; i++) {
    const input = { ...terms, yesStake, noStake, nonce: new Uint8Array(32).fill(i) };
    try {
      const a = await prepareAuraProofMarket({ ...input, program: oldProgram.address });
      const b = await prepareAuraIndependentMarket({ ...input, program: newProgram.address, walletReserve: R });
      assert.deepEqual(a.opening, b.opening.subarray(0, a.opening.length));
      return [a, b];
    } catch (e) {
      if (!e.message.includes('required PDA bump')) throw e;
    }
  }
  assert.fail('No compatible nonce');
}

async function run(market, empty, order) {
  const { program, yesStake, noStake } = market;
  const independent = program === newProgram.address;
  const deposit = independent ? rent5 : rent4;
  const reserve = independent ? R : 0n;
  const bank = new LiteSVM().withSigverify(true);
  bank.addProgram(program, independent ? v5 : v4);
  bank.warpToSlot(1n);
  // Keep both versions' pre-settlement balances identical. A separate payer covers every fee.
  for (const [key, amount] of [[yes, R + yesStake + reserve + deposit], [no, R + noStake + reserve],
    [payer, 100_000_000n], [sink, R]]) bank.airdrop(key.address, sdk.lamports(amount));
  const balance = key => bank.getBalance(key) ?? 0n;
  const balances = () => [balance(yes.address), balance(no.address), balance(market.market)];
  const bytes = () => Buffer.from(bank.getAccount(market.market).data);
  const read = () => (independent ? decodeAuraIndependentMarket : decodeAuraProofMarket)(program, market.market, bytes());
  async function send(ix, ...signers) {
    const tx = await sdk.pipe(sdk.createTransactionMessage({ version: 0 }),
      m => sdk.setTransactionMessageFeePayerSigner(payer, m),
      m => bank.setTransactionMessageLifetimeUsingLatestBlockhash(m),
      m => sdk.appendTransactionMessageInstruction(ix, m),
      m => sdk.addSignersToTransactionMessage(signers, m), sdk.signTransactionMessageWithSigners);
    const result = bank.sendTransaction(tx);
    bank.expireBlockhash();
    return result;
  }
  async function accept(...args) {
    const result = await send(...args);
    assert.ok(!(result instanceof FailedTransactionMetadata), result.toString());
  }
  async function rejectRepeat(ix) {
    const before = [balances(), bytes()];
    const result = await send(ix);
    assert.ok(result instanceof FailedTransactionMetadata);
    assert.equal(result.err().index, 0, result.toString());
    assert.deepEqual([balances(), bytes()], before);
  }

  await accept((independent ? fundAuraIndependentMarket : fundAuraProofMarket)(market, deposit), yes, no);
  const funded = deposit + yesStake + noStake + 2n * reserve;
  assert.deepEqual(balances(), [R, R, funded]);
  bank.warpToSlot(terms.cutoff);
  for (const key of publishers.slice(0, 2))
    await accept(reportAuraProofMarket(market, key.address, 'yes', 'Reading +1'), key);
  bank.warpToSlot(terms.reportBy);
  await accept(challengeAuraProofMarket(market, no.address, 'no', 'Reading -1'), no);
  await accept(challengeAuraProofMarket(market, yes.address, 'no', 'Reading -2'), yes);
  bank.warpToSlot(terms.challengeBy);
  for (const [i, key] of reviewers.slice(0, 2).entries())
    await accept(reviewAuraProofMarket(market, key.address, 'no', 'Reading -' + (i + 1)), key);
  for (const [side, key] of [['yes', yes], ['no', no]]) {
    if (empty.includes(side))
      await accept(getTransferSolInstruction({ source: key, destination: sink.address, amount: sdk.lamports(R) }), key);
  }
  bank.warpToSlot(resolveBy);
  const record = await read();
  assert.equal(record.status, 'funded');
  assert.equal(record.reviews.length, 2);
  assert.ok(!record.quorum);
  const start = balances();
  assert.deepEqual(start, [empty.includes('yes') ? 0n : R, empty.includes('no') ? 0n : R, funded]);
  const data = bytes();
  const ix = independent ? finalizeAuraIndependentMarket(market) : closeAuraProofMarket(market);
  if (independent) assert.deepEqual(ix.accounts.map(a => a.address), [market.market]);
  const result = await send(ix);
  const rejected = result instanceof FailedTransactionMetadata;
  assert.equal(rejected, !independent && (start[0] + yesStake < R || start[1] + noStake < R), result.toString());
  if (rejected) {
    assert.match(result.toString(), /InsufficientFundsForRent/);
    assert.deepEqual([balances(), bytes()], [start, data]);
    return { start, status: (await read()).status, error: 'InsufficientFundsForRent', end: balances() };
  }
  const { status, finalSlot } = await read();
  assert.equal(status, 'refunded-dispute');
  assert.equal(finalSlot, resolveBy);
  const decision = balances();
  await rejectRepeat(ix);
  let partial;
  if (independent) {
    assert.deepEqual(decision, start);
    const expected = [...start];
    for (const side of order) {
      const release = releaseAuraIndependentMarket(market, side);
      await accept(release);
      const amount = reserve + (side === 'yes' ? yesStake : noStake);
      expected[side === 'yes' ? 0 : 1] += amount;
      expected[2] -= amount;
      assert.deepEqual(balances(), expected);
      partial ??= balances();
      await rejectRepeat(release);
    }
    assert.deepEqual((await read()).due, { yes: 0n, no: 0n });
  }
  const end = balances();
  assert.deepEqual(end, [start[0] + yesStake + reserve, start[1] + noStake + reserve, deposit]);
  return independent ? { decision, partial, end, status } : { start, end, status };
}

const near = [R - 1n, R, R + 1n];
const cases = [[120_000n, 280_000n], ...near.flatMap(y => near.map(n => [y, n]))];
const rows = [];
for (const stakes of cases) {
  const [legacy, current] = await pair(...stakes);
  for (const empty of [[], ['yes'], ['no'], ['yes', 'no']]) {
    const original = await run(legacy, empty);
    const a = await run(current, empty, ['yes', 'no']);
    const b = await run(current, empty, ['no', 'yes']);
    assert.deepEqual(a.decision, b.decision);
    assert.deepEqual(a.end, b.end);
    rows.push({ stakes, empty, v4: original, v5: { status: a.status, decision: a.decision,
      afterYesFirst: a.partial, afterNoFirst: b.partial, endBothOrders: a.end } });
  }
}
const blocked = rows.filter(row => row.v4.error).length;
const report = {
  unit: 'lamports', stakeOrder: ['yes', 'no'], balanceOrder: ['yes', 'no', 'market'],
  walletMinimum: R, rent4, rent5, resolveBy,
  counts: { scenarios: rows.length, v4RentRollbacks: blocked, v4Completed: rows.length - blocked,
    v5Completed: rows.length * 2 }, rows,
};
// Fixture amounts are below the JSON safe integer bound.
console.log(JSON.stringify(report, (_, value) => typeof value === 'bigint' ? Number(value) : value));
