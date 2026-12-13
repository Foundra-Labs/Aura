import assert from 'node:assert/strict';
import { execFile } from 'node:child_process';
import { createHash } from 'node:crypto';
import { mkdtemp, readFile, rm, writeFile } from 'node:fs/promises';
import { tmpdir } from 'node:os';
import { join } from 'node:path';
import { fileURLToPath } from 'node:url';
import { promisify } from 'node:util';
import { decodeAuraProofMarket } from './aura-proof-market-client.mjs';
import { connectDevnet } from './forecast-proof.mjs';
import { verifyMarketSettlement } from './verify-aura-market-example.mjs';

const publishedProof = new URL('./pilot/oracle/rehearsal-proof.json', import.meta.url);
const publisher = fileURLToPath(new URL('./.lake/build/bin/aura-block-publisher', import.meta.url));
const run = promisify(execFile);

async function observeWithLean(terms, cutoff) {
  const directory = await mkdtemp(join(tmpdir(), 'aura-rehearsal-'));
  try {
    const termsPath = join(directory, 'terms.json');
    await writeFile(termsPath, terms, { flag: 'wx', mode: 0o600 });
    const { stdout } = await run(publisher, [termsPath, String(cutoff)], {
      env: { ...process.env, AURA_PUBLISHER_RPC: 'https://api.devnet.solana.com' },
      encoding: 'utf8', timeout: 65_000, maxBuffer: 16_384,
    });
    return JSON.parse(stdout);
  } finally {
    await rm(directory, { recursive: true, force: true });
  }
}

const [file, ...extra] = process.argv.slice(2);
assert.equal(extra.length, 0, 'Usage: npm run verify:aura-rehearsal -- [proof.json]');
const proof = JSON.parse(await readFile(file ?? publishedProof, 'utf8'));
assert.equal(proof.format, 'foundra-aura/audit/v1');
const { rehearsal } = proof;
assert.equal(rehearsal.network, 'solana:devnet');
assert.equal(rehearsal.custody, 'foundra-operated');
assert.equal(rehearsal.reports.length, 3);
const terms = Buffer.from(proof.terms, 'base64').toString('utf8');
const evidence = Buffer.from(proof.evidence, 'base64').toString('utf8');
const rpc = await connectDevnet({ paceRequests: true });
const { record, opening, reports, closing } = await verifyMarketSettlement(rpc, {
  program: proof.program,
  market: proof.market,
  terms,
  evidence,
  finalSlot: rehearsal.closing.slot,
  payout: { yesAmount: rehearsal.payoutLamports.yes, noAmount: rehearsal.payoutLamports.no },
  opening: rehearsal.funding.signature,
  reports: rehearsal.reports.map(report => report.signature),
  closing: rehearsal.closing.signature,
});

assert.equal(proof.account.owner, record.program);
assert.equal(proof.account.executable, false);
assert.equal(proof.account.data[1], 'base64');
assert.ok(Number.isSafeInteger(proof.finalizedSlot) && BigInt(proof.finalizedSlot) >= record.finalSlot);
const snapshot = await decodeAuraProofMarket(record.program, record.market, Buffer.from(proof.account.data[0], 'base64'));
assert.deepEqual(snapshot, record);
assert.equal(opening.slot, BigInt(rehearsal.funding.slot));
assert.equal(opening.transaction.message.header.numRequiredSignatures, 2);
assert.equal(closing.slot, BigInt(rehearsal.closing.slot));
assert.equal(record.quorum.outcome, rehearsal.outcome);
assert.deepEqual(rehearsal.stakeLamports, { yes: String(record.yesStake), no: String(record.noStake) });
for (const [index, signed] of reports.entries()) {
  const expected = rehearsal.reports[index];
  assert.equal(signed.slot, BigInt(expected.slot));
  assert.equal(signed.transaction.message.header.numRequiredSignatures, 1);
  assert.equal(signed.transaction.message.accountKeys[0], expected.publisher);
  assert.equal(record.reports[index].publisher, expected.publisher);
  assert.equal(record.reports[index].outcome, rehearsal.outcome);
  assert.equal(record.reports[index].evidenceHash.toString('hex'), rehearsal.evidenceSha256);
}

const observed = await observeWithLean(terms, record.cutoff);
assert.equal(observed.document, evidence, 'The finalized source returned different evidence bytes.');
assert.equal(observed.evidenceSha256, rehearsal.evidenceSha256);
assert.equal(observed.termsSha256, createHash('sha256').update(terms).digest('hex'));
assert.equal(observed.verdict, rehearsal.outcome);
assert.equal(observed.slot, rehearsal.source.blockSlot);
assert.equal(observed.count, rehearsal.source.transactionCount);
assert.equal(JSON.parse(observed.document).minimumTransactions, rehearsal.source.minimumTransactions);
console.log(`Verified two funding signatures, three publisher reports, and the finalized payout at slot ${closing.slot}.`);
console.log(`Lean reproduced ${observed.count} transactions in finalized source block ${observed.slot}, with verdict ${observed.verdict}.`);
