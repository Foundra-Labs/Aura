import assert from 'node:assert/strict';
import { readFile } from 'node:fs/promises';
import * as sdk from '@solana/kit';
import { readMarketExampleFixture, recordMarketExampleFixture } from './aura-market-example-fixture.mjs';
import { verifyAuraProgram } from './aura-proof-market-codec.mjs';
import {
  closeAuraProofMarket, fundAuraProofMarket, matchesAuraProofEvidence, matchesAuraProofTerms,
  prepareAuraProofMarket, readAuraProofMarket, reportAuraProofMarket,
} from './aura-proof-market-client.mjs';
import { connectDevnet } from './forecast-proof.mjs';
import { PROOF_MARKET_BINARY_SHA256, PROOF_MARKET_PROGRAM } from './pilot/aura-market-deployment.js';
import { connectBlockRpc, measureBlockObservation } from './range-block-observation.mjs';
import { balances, checkInstruction, finalizedTransaction, timeout } from './settlement-reserve-devnet.mjs';

export async function verifyMarketSettlement(rpc, example) {
  assert.equal(example.program, PROOF_MARKET_PROGRAM);
  const getAccount = async key => (await rpc.getAccountInfo(sdk.address(key),
    { encoding: 'base64', commitment: 'finalized' }).send(timeout())).value;
  const { deploymentSlot } = await verifyAuraProgram(sdk, example.program, getAccount, PROOF_MARKET_BINARY_SHA256);

  const record = await readAuraProofMarket(rpc, example.program, example.market);
  assert.ok(matchesAuraProofTerms(record, example.terms) && matchesAuraProofEvidence(record, example.evidence));
  assert.equal(record.finalSlot, BigInt(example.finalSlot));
  assert.equal(record.payout?.yesAmount, BigInt(example.payout.yesAmount));
  assert.equal(record.payout?.noAmount, BigInt(example.payout.noAmount));

  const [opening, closing, ...reports] = await Promise.all(
    [example.opening, example.closing, ...example.reports].map(id => finalizedTransaction(rpc, id)),
  );
  assert.ok(deploymentSlot <= opening.slot,
    'The verified program version must predate wager funding.');
  const market = await prepareAuraProofMarket({ ...record, termsDocument: example.terms });
  assert.equal(market.market, example.market);
  const pot = market.yesStake + market.noStake;
  const [escrowBeforeClose, rent] = balances(closing, market.market);
  assert.equal(escrowBeforeClose - rent, pot);
  assert.deepEqual(balances(opening, market.market), [0n, rent + pot]);
  assert.ok(opening.slot < market.acceptBy);
  assert.equal(closing.slot, record.finalSlot);
  checkInstruction(opening, fundAuraProofMarket(market, rent));
  checkInstruction(closing, closeAuraProofMarket(record));

  function signers(tx) {
    const { accountKeys, header } = tx.transaction.message;
    return accountKeys.slice(0, Number(header.numRequiredSignatures));
  }

  for (const key of [market.yesWallet, market.noWallet]) assert.ok(signers(opening).includes(key));
  assert.equal(reports.length, record.reports.length);
  for (const [index, tx] of reports.entries()) {
    const report = record.reports[index];
    assert.equal(tx.slot, report.slot);
    assert.ok(signers(tx).includes(report.publisher));
    checkInstruction(tx, reportAuraProofMarket(record, report.publisher, report.outcome, example.evidence));
  }
  for (const [key, amount] of [[record.yesWallet, record.payout.yesAmount], [record.noWallet, record.payout.noAmount]]) {
    const [before, after] = balances(closing, key);
    const fee = signers(closing)[0] === key ? closing.meta.fee : 0n;
    assert.equal(after - before + fee, amount);
  }
  return { record, opening, reports, closing };
}

export async function verifyMarketExample({ rpc, connectSource }) {
  const example = JSON.parse(await readFile(new URL('./pilot/aura-market-example.json', import.meta.url), 'utf8'));
  const { record } = await verifyMarketSettlement(rpc, example);
  const source = await measureBlockObservation(await connectSource(), record.cutoff);
  assert.equal(JSON.stringify(source), example.evidence, 'The finalized source returned different evidence bytes.');
  const threshold = BigInt(JSON.parse(example.terms).threshold);
  assert.equal(record.quorum.outcome, BigInt(source.bounds[0]) >= threshold ? 'yes' : 'no');
  return { record, source, example };
}

if (import.meta.main) {
  const [mode, path, ...extra] = process.argv.slice(2);
  assert.ok(extra.length === 0 && (mode === undefined || mode === '--replay' || (mode === '--capture' && path)),
    'Usage: node --use-env-proxy verify-aura-market-example.mjs [--capture <new-file> | --replay [fixture-file]]');
  const inputs = mode === '--replay' ? await readMarketExampleFixture(path)
    : mode === '--capture' ? await recordMarketExampleFixture()
    : { rpc: await connectDevnet({ paceRequests: true }), connectSource: connectBlockRpc };
  const { record, source } = await verifyMarketExample(inputs);
  if (mode === '--replay') {
    inputs.verifyConsumed();
    console.log(`Replayed pinned devnet RPC observations for ${record.market}. Block ${source.blockSlot} had ${source.bounds[0]} transactions.`);
    console.log(`Recorded payouts in lamports: Yes ${record.payout.yesAmount}, No ${record.payout.noAmount}.`);
  } else {
    if (mode === '--capture') console.log(`Recorded devnet RPC fixture with SHA-256 ${await inputs.save(path)}.`);
    console.log(`Verified ${record.market} on Solana devnet. Block ${source.blockSlot} had ${source.bounds[0]} transactions.`);
    console.log(`Finalized payouts in lamports: Yes ${record.payout.yesAmount}, No ${record.payout.noAmount}.`);
  }
}
