import assert from 'node:assert/strict';
import { createHash } from 'node:crypto';
import { readFile } from 'node:fs/promises';
import * as sdk from '@solana/kit';
import { test } from 'node:test';
import {
  fundAuraProofMarket, prepareAuraProofMarket,
} from '../aura-proof-market-client.mjs';
import { verifyPilot } from './aura-hosted-audit.mjs';

const aura = new URL('../', import.meta.url);
const example = JSON.parse(await readFile(new URL('pilot/aura-market-example.json', aura)));
const bytes = await readFile(new URL('fixtures/aura-market-example-devnet.json', aura));
assert.equal(createHash('sha256').update(bytes).digest('hex'), '9970c9f5b254a1cd629f6107e5c7af4297d66ce61e5b99f27cb3f859b5b25f82');
const fixture = JSON.parse(bytes, (_, value) => value?.$bigint ? BigInt(value.$bigint) : value);
const original = byMethod => new Map(fixture.records.filter(row => row.method === byMethod).map(row => [row.params[0], row.result]));
const txs = original('getTransaction');
const payer = key => txs.get(key).transaction.message.accountKeys[0];

function mockRpc() {
  const accounts = structuredClone(original('getAccountInfo'));
  const transactions = structuredClone(txs);
  return {
    accounts, transactions,
    getGenesisHash: () => ({ send: async () => 'EtWTRABZaYq6iMfeYKouRu166VU2xqa1wcaWoxPkrZBG' }),
    getAccountInfo: key => ({ send: async () => accounts.get(key) }),
    getTransaction: key => ({ send: async () => transactions.get(key) ?? null }),
  };
}

const entry = {
  market: example.market, expect: 'yes', terms: example.terms,
  yesWallet: 'ESVNMeQWf3tDJUATuzSr8Dvm6T25szXm3zaWUaEKJr6h', noWallet: '8wadkdMXJeMTNRVPYiTdfKAfhSL97rDcyNyvwdLhv5JN',
  yesStake: '120000', noStake: '280000',
  opening: { signature: example.opening, feePayer: payer(example.opening) },
  closing: { signature: example.closing, feePayer: payer(example.closing) },
  reports: example.reports.map(signature => ({ signature, feePayer: payer(signature),
    publisher: txs.get(signature).transaction.message.accountKeys[1], evidence: example.evidence })),
};
const manifest = (...markets) => ({ format: 'foundra-aura/devnet-pilot-audit/v1', markets });

test('checks the pinned archived payout accounting and finalized signature roles', async () => {
  const { markets: [paid] } = await verifyPilot(mockRpc(), manifest(entry));
  assert.equal(paid.accountingLamports.paidYes, 400000n);
  assert.equal(paid.accountingLamports.paidNo, 0n);
  assert.equal(paid.accountingLamports.rentPaidByYesAndRetainedInEscrow, 1442000n);
  assert.equal(paid.opening.networkFeeLamports, 15000n);
  assert.equal(paid.closing.networkFeeLamports, 5000n);
  assert.equal(paid.accountingLamports.platformFee, 0n);
  assert.deepEqual(new Set(paid.opening.signatures.map(({ wallet }) => wallet)), new Set([entry.yesWallet, entry.noWallet, entry.opening.feePayer]));
  assert.deepEqual(paid.closing.signatures, [{ wallet: entry.closing.feePayer, signature: entry.closing.signature }]);
});

function makeSyntheticRefund(rpc) {
  const snapshot = rpc.accounts.get(example.market);
  const data = Buffer.from(snapshot.value.data[0], 'base64');
  data.writeBigUInt64LE(5n);
  data.fill(0, 288);
  snapshot.value.data[0] = data.toString('base64');
  const closing = rpc.transactions.get(example.closing);
  const keys = closing.transaction.message.accountKeys;
  closing.meta.postBalances[keys.indexOf(entry.yesWallet)] -= 280000n;
  closing.meta.postBalances[keys.indexOf(entry.noWallet)] += 280000n;
  return { ...entry, expect: 'zero-report-refund', reports: [] };
}

async function makeSyntheticRematch(rpc) {
  const snapshot = structuredClone(original('getAccountInfo').get(example.market));
  const data = Buffer.from(snapshot.value.data[0], 'base64');
  const slotOffset = 500n;
  for (const offset of [8, 16, 24, 48, 296, 344]) {
    data.writeBigUInt64LE(data.readBigUInt64LE(offset) + slotOffset, offset);
  }
  const market = await prepareAuraProofMarket({ program: example.program, termsDocument: example.terms,
    yesWallet: entry.yesWallet, noWallet: entry.noWallet, yesStake: 120000n, noStake: 280000n,
    publishers: [184, 216, 248].map(offset => sdk.getAddressDecoder().decode(data.subarray(offset, offset + 32))),
    acceptBy: data.readBigUInt64LE(8), cutoff: data.readBigUInt64LE(16), reportBy: data.readBigUInt64LE(24) });
  market.nonce.copy(data, 152);
  snapshot.value.data[0] = data.toString('base64');
  rpc.accounts.set(market.market, snapshot);

  let id = 0;
  const cloneTx = submission => {
    const tx = structuredClone(txs.get(submission.signature));
    tx.slot += slotOffset;
    const message = tx.transaction.message;
    message.accountKeys[message.accountKeys.indexOf(example.market)] = market.market;
    // Structurally valid placeholders for synthetic observations. No transaction is signed or sent.
    tx.transaction.signatures = tx.transaction.signatures.map(() => sdk.getBase58Decoder().decode(Buffer.alloc(64, ++id)));
    const signature = tx.transaction.signatures[0];
    rpc.transactions.set(signature, tx);
    return { ...submission, signature };
  };
  const opening = cloneTx(entry.opening);
  const tx = rpc.transactions.get(opening.signature);
  tx.transaction.message.instructions[0].data = sdk.getBase58Decoder().decode(fundAuraProofMarket(market, 1442000n).data);
  return { ...entry, market: market.market, rematchOf: entry.market, opening, closing: cloneTx(entry.closing), reports: entry.reports.map(cloneTx) };
}

test('synthetic zero reports refund exactly and a separately opened rematch pays the winner', async () => {
  const rpc = mockRpc();
  const entryRefund = makeSyntheticRefund(rpc);
  const rematch = await makeSyntheticRematch(rpc);
  const { markets: [refunded, paid] } = await verifyPilot(rpc, manifest(entryRefund, rematch));
  assert.deepEqual(refunded.reports, []);
  assert.equal(refunded.quorum, null);
  assert.equal(refunded.accountingLamports.paidYes, 120000n);
  assert.equal(refunded.accountingLamports.paidNo, 280000n);
  assert.equal(paid.accountingLamports.paidYes, 400000n);
  assert.ok(paid.opening.slot > refunded.closing.slot);
  assert.equal(paid.rematchOf, refunded.market);
});

test('fails closed on wrong fee payer, digest, program hash, or unknown finality', async () => {
  const incorrectFee = { ...entry, closing: { ...entry.closing, feePayer: entry.yesWallet } };
  await assert.rejects(() => verifyPilot(mockRpc(), manifest(incorrectFee)), /Unexpected fee payer/);
  const reports = entry.reports.map(report => ({ ...report, evidence: report.evidence + '\n' }));
  await assert.rejects(() => verifyPilot(mockRpc(), manifest({ ...entry, reports })), /Unexpected exact evidence digest/);
  const wrongCodeRcp = mockRpc();
  const dataAccount = [...wrongCodeRcp.accounts.values()].find(row => !row.value.executable &&
    row.value.owner === 'BPFLoaderUpgradeab1e11111111111111111111111');
  const data = Buffer.from(dataAccount.value.data[0], 'base64');
  data[45] ^= 1;
  dataAccount.value.data[0] = data.toString('base64');
  await assert.rejects(() => verifyPilot(wrongCodeRcp, manifest(entry)), /deployed binary differs/);
  const missingClose = mockRpc();
  missingClose.transactions.delete(entry.closing.signature);
  await assert.rejects(() => verifyPilot(missingClose, manifest(entry)), /no finalized observation/);
  const wrongGenesis = { getGenesisHash: () => ({ send: async () => 'other-network' }) };
  await assert.rejects(() => verifyPilot(wrongGenesis, manifest(entry)), /did not identify as Solana devnet/);
});
