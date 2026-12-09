import assert from 'node:assert/strict';
import { readFile } from 'node:fs/promises';
import * as sdk from '@solana/kit';
import { createAuraProofMarketCodec, verifyAuraProgram } from '../aura-proof-market-codec.mjs';
import {
  closeAuraProofMarket, fundAuraProofMarket, prepareAuraProofMarket, reportAuraProofMarket,
} from '../aura-proof-market-client.mjs';
import {
  PROOF_MARKET_BINARY_SHA256, PROOF_MARKET_PROGRAM,
} from '../pilot/aura-market-deployment.js';
import { balances, checkInstruction, finalizedTransaction, timeout } from '../settlement-reserve-devnet.mjs';

const codec = createAuraProofMarketCodec(sdk);
const rpcUrl = 'https://api.devnet.solana.com';
const devnetGenesis = 'EtWTRABZaYq6iMfeYKouRu166VU2xqa1wcaWoxPkrZBG';
const format = 'foundra-aura/devnet-pilot-audit/v1';

class Unverified extends Error {}

async function observe(request, label) {
  let response;
  try {
    response = await request.send(timeout());
  } catch {
    throw new Unverified(label + ': RPC unavailable.');
  }
  if (response === null || response === undefined) throw new Unverified(label + ': no finalized observation.');
  return response;
}

async function account(rpc, address, options) {
  const result = await observe(rpc.getAccountInfo(sdk.address(address), options), address);
  if (!result.context || result.value == null) throw new Unverified(address + ': no finalized account.');
  assert.equal(result.value.data?.[1], 'base64', 'Expected full base64 account bytes.');
  return result;
}

export async function verifyDeployment(rpc) {
  const genesis = await observe(rpc.getGenesisHash(), 'devnet genesis');
  assert.equal(genesis, devnetGenesis, 'The endpoint did not identify as Solana devnet.');
  const accounts = new Map();
  await verifyAuraProgram(sdk, PROOF_MARKET_PROGRAM, async key => {
    const result = await account(rpc, key, { encoding: 'base64', commitment: 'finalized' });
    accounts.set(key, result);
    return result.value;
  }, PROOF_MARKET_BINARY_SHA256);

  const programData = [...accounts.keys()].find(key => key !== PROOF_MARKET_PROGRAM);
  const deployed = accounts.get(programData);
  const slot = Buffer.from(deployed.value.data[0], 'base64').readBigUInt64LE(4);
  assert.ok(slot <= BigInt(deployed.context.slot), 'ProgramData upgrade slot is ahead of finalized account context.');
  return { network: 'solana:devnet', genesis, program: PROOF_MARKET_PROGRAM, programData, deployedSha256: PROOF_MARKET_BINARY_SHA256,
    lastUpgradeSlot: slot, finalizedSlot: deployed.context.slot };
}

function amount(value) {
  assert.equal(typeof value, 'string', 'Use exact decimal strings for lamports.');
  assert.match(value, /^[1-9][0-9]{0,19}$/, 'Expected a positive lamport amount.');
  return BigInt(value);
}

function readSubmission(input) {
  return { signature: sdk.signature(input.signature), feePayer: sdk.address(input.feePayer) };
}

function normalize(input) {
  assert.equal(input.format, format);
  assert.ok(Array.isArray(input.markets) && input.markets.length > 0, 'Provide at least one expected market.');
  const markets = input.markets.map(entry => {
    assert.ok(['yes', 'no', 'zero-report-refund'].includes(entry.expect), 'Choose an exact settlement kind.');
    assert.ok(typeof entry.terms === 'string' && entry.terms.length > 0, 'Provide exact, nonempty terms bytes.');
    assert.ok(Array.isArray(entry.reports) && entry.reports.length <= 3, 'Supply each report transaction.');
    const reports = entry.reports.map(report => {
      assert.ok(typeof report.evidence === 'string' && report.evidence.length > 0, 'Provide exact report evidence bytes.');
      return { ...readSubmission(report), publisher: sdk.address(report.publisher), evidence: report.evidence };
    });
    assert.equal(new Set(reports.map(report => report.publisher)).size, reports.length, 'Duplicate expected publisher.');
    return {
      market: sdk.address(entry.market), expect: entry.expect, terms: entry.terms,
      yesWallet: sdk.address(entry.yesWallet), noWallet: sdk.address(entry.noWallet),
      yesStake: amount(entry.yesStake), noStake: amount(entry.noStake),
      opening: readSubmission(entry.opening), closing: readSubmission(entry.closing), reports,
      rematchOf: entry.rematchOf === undefined ? undefined : sdk.address(entry.rematchOf),
    };
  });
  assert.equal(new Set(markets.map(entry => entry.market)).size, markets.length, 'Duplicate expected market.');
  const ids = markets.flatMap(entry => [entry.opening, entry.closing, ...entry.reports].map(tx => tx.signature));
  assert.equal(new Set(ids).size, ids.length, 'Duplicate expected transaction.');
  return markets;
}

async function finalTransaction(rpc, spec) {
  // The existing helper checks successful finalized execution and matches the ID.
  const reads = { getTransaction: (...params) => ({
    send: () => observe(rpc.getTransaction(...params), spec.signature),
  }) };
  return finalizedTransaction(reads, spec.signature);
}

function checkSignedInstruction(tx, spec, instruction, neededSigners) {
  const { message, signatures } = tx.transaction;
  const required = Number(message.header.numRequiredSignatures);
  const declared = [...new Set([spec.feePayer, ...neededSigners])];
  assert.equal(message.accountKeys[0], spec.feePayer, 'Unexpected fee payer.');
  assert.equal(required, declared.length, 'Unexpected signer count.');
  assert.equal(signatures.length, required, 'Incomplete signature list.');
  signatures.forEach(sdk.signature);
  const signers = message.accountKeys.slice(0, required);
  assert.deepEqual(new Set(signers), new Set(declared), 'Unexpected transaction signers.');
  assert.ok(!message.addressTableLookups?.length, 'Lookup tables are outside this pilot transcript.');
  assert.equal(message.instructions.length, 1, 'Expected a standalone Aura transaction.');
  checkInstruction(tx, { ...instruction, data: Buffer.from(instruction.data) });
  return signers;
}

function checkMovement(tx, feePayer, amounts) {
  const keys = tx.transaction.message.accountKeys;
  assert.equal(new Set(keys).size, keys.length, 'Duplicate transaction account key.');
  assert.equal(tx.meta.preBalances.length, keys.length, 'Incomplete account balances.');
  assert.equal(tx.meta.postBalances.length, keys.length, 'Incomplete account balances.');
  assert.ok(typeof tx.meta.fee === 'bigint' && tx.meta.fee >= 0n, 'Missing network fee.');
  for (const key of Object.keys(amounts)) assert.ok(keys.includes(key), 'Missing expected balance account.');
  for (const key of keys) {
    const [before, after] = balances(tx, key);
    assert.equal(after - before, (amounts[key] ?? 0n) - (key === feePayer ? tx.meta.fee : 0n),
      'Unexpected balance movement for ' + key);
  }
}

async function verifyMarket(rpc, deployment, entry) {
  const recorded = await account(rpc, entry.market, { commitment: 'finalized', encoding: 'base64' });
  const record = await codec.readAccount(deployment.program, entry.market, recorded.value);
  assert.equal(record.yesWallet, entry.yesWallet, 'Unexpected Yes wallet.');
  assert.equal(record.noWallet, entry.noWallet, 'Unexpected No wallet.');
  assert.equal(record.yesStake, entry.yesStake, 'Unexpected Yes stake.');
  assert.equal(record.noStake, entry.noStake, 'Unexpected No stake.');
  if (record.status === 'funded') throw new Unverified(entry.market + ': the finalized account remains funded.');
  assert.equal(record.status, entry.expect === 'zero-report-refund' ? 'refunded-no-quorum' : 'paid-' + entry.expect);
  if (entry.expect === 'zero-report-refund') {
    assert.equal(record.reports.length, 0, 'A zero-report refund requires all publisher slots to be empty.');
    assert.equal(record.quorum, undefined);
  } else {
    assert.equal(record.quorum?.outcome, entry.expect);
  }
  assert.equal(entry.reports.length, record.reports.length, 'Expected one finalized transaction for every stored report.');
  const market = await prepareAuraProofMarket({ ...record, termsDocument: entry.terms });
  assert.equal(market.market, entry.market, 'Exact terms bytes and account state must derive the market address.');
  assert.deepEqual(market.termsHash, Buffer.from(record.termsHash), 'Unexpected terms digest.');

  const opening = await finalTransaction(rpc, entry.opening);
  const closing = await finalTransaction(rpc, entry.closing);
  assert.ok(deployment.lastUpgradeSlot < opening.slot, 'Expected verified deployment in a slot before opening.');
  assert.ok(opening.slot < record.acceptBy, 'Opening missed the funding deadline.');
  assert.equal(closing.slot, record.finalSlot, 'The finalized closing slot differs from the account.');
  if (BigInt(recorded.context.slot) < closing.slot) throw new Unverified(entry.market + ': finalized account context predates close.');

  const pot = entry.yesStake + entry.noStake;
  const [beforeClose, rent] = balances(closing, entry.market);
  assert.ok(rent > 0n, 'Expected an escrow rent deposit.');
  assert.equal(beforeClose, pot + rent, 'Escrow did not hold exactly the pot plus rent.');
  assert.deepEqual(balances(opening, entry.market), [0n, pot + rent]);
  assert.equal(recorded.value.lamports, rent, 'The settled escrow no longer holds the opening rent balance.');
  const openingSigners = checkSignedInstruction(opening, entry.opening, fundAuraProofMarket(market, rent), [entry.yesWallet, entry.noWallet]);
  const closingSigners = checkSignedInstruction(closing, entry.closing, closeAuraProofMarket(record), []);
  checkMovement(opening, entry.opening.feePayer, { [entry.market]: pot + rent,
    [entry.yesWallet]: -(entry.yesStake + rent), [entry.noWallet]: -entry.noStake });
  checkMovement(closing, entry.closing.feePayer, { [entry.market]: -pot,
    [entry.yesWallet]: record.payout.yesAmount, [entry.noWallet]: record.payout.noAmount });
  assert.equal(record.payout.yesAmount + record.payout.noAmount, pot, 'Platform must collect none of the escrow pot.');

  const reports = [];
  for (const report of record.reports) {
    const spec = entry.reports.find(candidate => candidate.publisher === report.publisher);
    assert.ok(spec, 'Missing declared publisher transaction.');
    const tx = await finalTransaction(rpc, spec);
    assert.equal(tx.slot, report.slot, 'Report slot differs from stored slot.');
    const instruction = reportAuraProofMarket(record, report.publisher, report.outcome, spec.evidence);
    assert.deepEqual(instruction.data.subarray(-32), Buffer.from(report.evidenceHash), 'Unexpected exact evidence digest.');
    const signers = checkSignedInstruction(tx, spec, instruction, [report.publisher]);
    checkMovement(tx, spec.feePayer, {});
    reports.push({ ...summary(tx, spec, signers), publisher: report.publisher, outcome: report.outcome,
      evidenceSha256: Buffer.from(report.evidenceHash).toString('hex') });
  }

  return {
    market: entry.market, rematchOf: entry.rematchOf, status: record.status, nonce: Buffer.from(record.nonce).toString('hex'),
    termsSha256: Buffer.from(record.termsHash).toString('hex'), finalizedAccountSlot: recorded.context.slot,
    wallets: { yes: entry.yesWallet, no: entry.noWallet }, stakes: { yes: entry.yesStake, no: entry.noStake },
    publisherRoster: record.publishers, reportBy: record.reportBy,
    opening: summary(opening, entry.opening, openingSigners), reports,
    quorum: record.quorum ? { outcome: record.quorum.outcome, publishers: record.quorum.publishers,
      evidenceSha256: Buffer.from(record.quorum.evidenceHash).toString('hex') } : null,
    closing: summary(closing, entry.closing, closingSigners),
    accountingLamports: { pot, paidYes: record.payout.yesAmount, paidNo: record.payout.noAmount,
      rentPaidByYesAndRetainedInEscrow: rent, platformFee: 0n },
  };
}

function summary(tx, spec, signers) {
  const signatures = signers.map((wallet, position) => ({ wallet, signature: tx.transaction.signatures[position] }));
  return { signature: spec.signature, slot: tx.slot, signatures, feePayer: spec.feePayer, networkFeeLamports: tx.meta.fee };
}

export async function verifyPilot(rpc, input) {
  const entries = normalize(input);
  const deployment = await verifyDeployment(rpc);
  const markets = [];
  for (const entry of entries) {
    const market = await verifyMarket(rpc, deployment, entry);
    if (entry.rematchOf !== undefined) {
      const prior = markets.find(candidate => candidate.market === entry.rematchOf);
      assert.ok(prior, 'List the settled prior market before its rematch.');
      assert.deepEqual(new Set(Object.values(market.wallets)), new Set(Object.values(prior.wallets)), 'Rematch changed participants.');
      assert.notEqual(market.nonce, prior.nonce, 'Rematch reused the original nonce.');
      assert.ok(market.opening.slot > prior.closing.slot, 'Rematch opening must follow the earlier closing slot.');
    }
    markets.push(market);
  }
  return { deployment, markets };
}

if (import.meta.main) {
  try {
    const [input, ...extra] = process.argv.slice(2);
    assert.ok(input && extra.length === 0, 'Usage: node --use-env-proxy check-aura-settlement.mjs --deployment-only|MANIFEST.json');
    const rpc = sdk.createSolanaRpc(rpcUrl);
    const data = input === '--deployment-only' ? { deployment: await verifyDeployment(rpc) }
      : await verifyPilot(rpc, JSON.parse(await readFile(input, 'utf8')));
    console.log(JSON.stringify({ status: 'verified', evidence: 'finalized observations from public Solana devnet RPC',
      observedAt: new Date().toISOString(), ...data }, (_, value) => typeof value === 'bigint' ? value.toString() : value, 2));
  } catch (error) {
    const unverified = error instanceof Unverified;
    console.error(JSON.stringify({ status: unverified ? 'unverified' : 'check-failed', reason: error.message }));
    process.exitCode = unverified ? 2 : 1;
  }
}
