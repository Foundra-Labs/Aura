import assert from 'node:assert/strict';
import { createHash } from 'node:crypto';
import { mkdtemp, readFile, rm } from 'node:fs/promises';
import { tmpdir } from 'node:os';
import { join } from 'node:path';
import * as sdk from '@solana/kit';
import { FailedTransactionMetadata, LiteSVM, Rent } from 'litesvm';
import { AURA_PROOF_MARKET_SIZE } from '../aura-proof-market-codec.mjs';
import { getBoardWagerEvent, makeBoardWagerTerms } from '../pilot/aura-board-wager.mjs';
import { createMarketChain, documentChecks } from '../pilot/aura-market-chain.js';
import { PROOF_MARKET_BINARY_SHA256, PROOF_MARKET_PROGRAM } from '../pilot/aura-market-deployment.js';
import { verifyNoaaReceipt } from '../pilot/aura-noaa-receipt.mjs';
import { DEVNET_GENESIS } from '../pilot/direct-chain.js';
import { collectUpcomingEvidence } from './collect-upcoming-evidence.mjs';

const sha256 = bytes => createHash('sha256').update(bytes).digest('hex');
const hex = bytes => Buffer.from(bytes).toString('hex');
const stringify = value => JSON.stringify(value, (_, item) => typeof item === 'bigint' ? String(item) : item, 2);
const event = getBoardWagerEvent('anchorage-panc-temperature-2026-12-14');
const eventTermsSha256 = '78a69a8a90f1a26a3b59c4c0dd2472a629e02790c993c9b07f6e56113e0552a4';
const wagerTermsSha256 = 'ea14a52261cdea953fc6ca702dc1b2819b7e6d8f23496c24b70577c6e0b19cfe';
const terms = await makeBoardWagerTerms(event);
assert.equal(JSON.parse(terms).eventTermsSha256, eventTermsSha256);
assert.equal(sha256(terms), wagerTermsSha256);

const elf = await readFile(new URL('../build/aura-proof-market.so', import.meta.url));
assert.equal(sha256(elf), PROOF_MARKET_BINARY_SHA256, 'Use the certified Aura market binary.');
const svm = new LiteSVM().withSigverify(true);
svm.setRent(new Rent(2575n, 1.0, 50));
svm.addProgram(PROOF_MARKET_PROGRAM, elf);
svm.warpToSlot(100n);

const yesStake = 120_000n;
const noStake = 280_000n;
const rent = svm.minimumBalanceForRentExemption(BigInt(AURA_PROOF_MARKET_SIZE));
const feePerSignature = 5_000n;
assert.equal(rent, 1_442_000n);
const closeTime = Date.parse(event.closesAt);
const collectionStart = Date.parse(event.resolvesAfter);
const collectionEnd = Date.parse(event.captureThrough);
let now = closeTime - 15 * 60_000;
let submissions = 0;

async function localRpc(method, params) {
  switch (method) {
    case 'getGenesisHash': return DEVNET_GENESIS;
    case 'getSlot': return Number(svm.getClock().slot);
    case 'getAccountInfo': {
      const account = svm.getAccount(params[0]);
      return {
        context: { slot: Number(svm.getClock().slot) },
        value: account.exists ? { owner: account.programAddress, executable: account.executable,
          data: [Buffer.from(account.data).toString('base64'), 'base64'] } : null,
      };
    }
    case 'getMinimumBalanceForRentExemption':
      return Number(svm.minimumBalanceForRentExemption(BigInt(params[0])));
    case 'getLatestBlockhash':
      return { value: { blockhash: svm.latestBlockhash(), lastValidBlockHeight: 100_000 } };
    case 'isBlockhashValid': return { value: params[0] === svm.latestBlockhash() };
    case 'getFeeForMessage': {
      const message = sdk.getCompiledTransactionMessageDecoder().decode(Buffer.from(params[0], 'base64'));
      return { value: Number(feePerSignature) * message.header.numSignerAccounts };
    }
    case 'sendTransaction': {
      const transaction = sdk.getTransactionDecoder().decode(Buffer.from(params[0], 'base64'));
      const result = svm.sendTransaction(transaction);
      assert.ok(!(result instanceof FailedTransactionMetadata), result.toString());
      submissions++;
      svm.expireBlockhash();
      return sdk.getSignatureFromTransaction(transaction);
    }
    default: assert.fail(`Unexpected local RPC method ${method}`);
  }
}

const chain = createMarketChain(PROOF_MARKET_PROGRAM, localRpc, undefined, { sdk, now: () => now });
const balance = address => svm.getBalance(address) ?? 0n;
async function wallet() {
  const signer = await sdk.generateKeyPairSigner();
  const funds = 100_000_000n;
  const result = svm.airdrop(signer.address, sdk.lamports(funds));
  assert.ok(result && !(result instanceof FailedTransactionMetadata), result?.toString());
  assert.equal(balance(signer.address), funds);
  return signer;
}

function signWith(signer) {
  return async (transaction, address) => {
    assert.equal(address, signer.address);
    const [signatures] = await signer.signTransactions([transaction]);
    return { ...transaction, signatures: { ...transaction.signatures, ...signatures } };
  };
}

const [relayer, ...reporters] = await Promise.all(Array.from({ length: 4 }, wallet));
const definitions = [
  { id: 'original-kept', reports: ['original', 'original'], status: 'paid-yes', credits: [400_000n, 0n] },
  { id: 'correction-first-valid', reports: ['correction', 'correction'], status: 'paid-no', credits: [0n, 400_000n] },
  { id: 'split-editions', reports: ['original', 'correction'], status: 'refunded-no-quorum', credits: [yesStake, noStake] },
  { id: 'correction-too-late', reports: [], status: 'refunded-no-quorum', credits: [yesStake, noStake] },
];

const cases = [];
// Both wallets sign the pinned terms and fund every market before the rehearsal reads any source bytes.
for (const definition of definitions) {
  const [yes, no] = await Promise.all([wallet(), wallet()]);
  const balances = () => [balance(yes.address), balance(no.address)];
  const beforeFunding = balances();
  const invite = await chain.makeInvite({ termsDocument: terms, yesWallet: yes.address, noWallet: no.address,
    publishers: reporters.map(signer => signer.address), yesStake, noStake });
  const market = await chain.review(invite);
  const quote = await chain.quote(market);
  const approval = await chain.approve(market, quote, signWith(yes), true);
  await chain.fund(market, approval, signWith(no), true);
  const afterFunding = balances();
  assert.deepEqual(afterFunding, [beforeFunding[0] - yesStake - rent - 2n * feePerSignature, beforeFunding[1] - noStake]);
  assert.equal(balance(market.market), rent + yesStake + noStake);
  assert.equal(hex((await chain.read(market.market)).termsHash), wagerTermsSha256);
  cases.push({ ...definition, market, balances, beforeFunding, afterFunding });
}

const scratch = await mkdtemp(join(tmpdir(), 'aura-noaa-correction-'));
try {
  const fixtures = new URL('../fixtures/noaa-correction/', import.meta.url);
  const original = await readFile(new URL('original.json', fixtures));
  const correction = await readFile(new URL('correction.json', fixtures));
  const archivePath = directory => join(scratch, directory, 'evidence', `${event.id}.json`);
  async function collect(directory, times, bytes, status, expectedRequests = 1) {
    const stamps = times.values();
    let requests = 0;
    const outcomes = await collectUpcomingEvidence(join(scratch, directory), {
      events: [event],
      now: () => new Date(stamps.next().value),
      fetcher: async (url, options) => {
        requests++;
        assert.equal(url, event.sourceUrl);
        assert.equal(options.redirect, 'error');
        return new Response(bytes, { status: bytes === null ? 404 : 200 });
      },
    });
    assert.deepEqual(outcomes, [{ id: event.id, status }]);
    assert.equal(requests, expectedRequests);
  }

  await collect('original', [collectionStart, collectionStart], original, 'captured');
  const originalReceipt = await readFile(archivePath('original'));
  await collect('original', [collectionEnd], correction, 'exists', 0);
  assert.deepEqual(await readFile(archivePath('original')), originalReceipt);

  await collect('correction', [collectionStart], null, 'pending');
  await assert.rejects(() => readFile(archivePath('correction')), { code: 'ENOENT' });
  await collect('correction', [collectionEnd, collectionEnd], correction, 'captured');
  const correctionReceipt = await readFile(archivePath('correction'));

  await collect('late', [collectionEnd, collectionEnd + 1], correction, 'outside-window');
  await assert.rejects(() => readFile(archivePath('late')), { code: 'ENOENT' });

  const editions = {
    original: { receipt: originalReceipt, source: original, capturedAt: collectionStart, verdict: 'yes', value: '−5.0 °C' },
    correction: { receipt: correctionReceipt, source: correction, capturedAt: collectionEnd, verdict: 'no', value: '−5.1 °C' },
  };
  for (const edition of Object.values(editions)) {
    edition.replay = await verifyNoaaReceipt(edition.receipt, { expectedTermsSha256: eventTermsSha256 });
    assert.equal(edition.replay.verdict, edition.verdict);
    assert.equal(edition.replay.displayValue, edition.value);
    assert.equal(edition.replay.capturedAt, new Date(edition.capturedAt).toISOString());
    assert.equal(edition.replay.evidenceSha256, sha256(edition.source));
    assert.equal(edition.replay.receiptSha256, sha256(edition.receipt));
  }
  assert.notEqual(editions.original.replay.receiptSha256, editions.correction.replay.receiptSha256);

  const noSignature = () => assert.fail('The rejected action reached the signing step.');
  const { cutoff, reportBy } = cases[0].market;
  for (const { market } of cases) {
    assert.equal(market.cutoff, cutoff);
    assert.equal(market.reportBy, reportBy);
  }
  now = collectionEnd;
  svm.warpToSlot(cutoff);
  const splitMarket = cases[2].market.market;
  await assert.rejects(() => chain.report(splitMarket, reporters[0].address, 'no', originalReceipt, noSignature, terms),
    /verdict must match/);
  await assert.rejects(() => chain.report(splitMarket, reporters[0].address, 'yes', originalReceipt, noSignature, terms + '\n'),
    /exact committed market terms/);
  for (const scenario of cases) {
    scenario.signedReports = [];
    for (const [index, edition] of scenario.reports.entries()) {
      const { receipt, replay } = editions[edition];
      const publisher = reporters[index];
      const signature = await chain.report(scenario.market.market, publisher.address, replay.verdict, receipt, signWith(publisher), terms);
      scenario.signedReports.push({ publisher: publisher.address, outcome: replay.verdict, receiptSha256: replay.receiptSha256, signature });
    }
  }

  now = collectionEnd + 60 * 60_000;
  svm.warpToSlot(reportBy - 1n);
  await assert.rejects(() => chain.close(splitMarket, relayer.address, noSignature), /after reporting ends/);
  svm.warpToSlot(reportBy);
  const results = [];
  for (const { id, market, balances, beforeFunding, afterFunding, status, credits, reports, signedReports } of cases) {
    const key = market.market;
    const beforeClose = balances();
    assert.deepEqual(beforeClose, afterFunding);
    const relayerBefore = balance(relayer.address);
    const closeSignature = await chain.close(key, relayer.address, signWith(relayer));
    const afterClose = balances();
    const actualCredits = afterClose.map((value, index) => value - beforeClose[index]);
    assert.deepEqual(actualCredits, credits);
    assert.equal(actualCredits[0] + actualCredits[1], yesStake + noStake);
    const closeFee = relayerBefore - balance(relayer.address);
    assert.equal(closeFee, feePerSignature);
    assert.equal(balance(key), rent);

    const record = await chain.read(key);
    assert.equal(record.status, status);
    assert.equal(record.finalSlot, reportBy);
    const commitment = reports.length === 2 && reports[0] === reports[1] ? editions[reports[0]] : undefined;
    assert.equal(record.quorum?.outcome, commitment?.verdict);
    assert.deepEqual(record.reports.map(report => ({
      publisher: report.publisher, outcome: report.outcome, receiptSha256: hex(report.evidenceHash),
    })), signedReports.map(({ publisher, outcome, receiptSha256 }) => ({ publisher, outcome, receiptSha256 })));
    assert.deepEqual(await documentChecks(record, terms, commitment?.receipt),
      { terms: 'matched', evidence: commitment ? 'matched' : 'no-quorum', complete: true });

    function walletResult(index, address, stakeLamports) {
      return { address, stakeLamports, beforeFunding: beforeFunding[index], afterFunding: afterFunding[index],
        beforeClose: beforeClose[index], afterClose: afterClose[index], settlementCreditLamports: actualCredits[index] };
    }
    results.push({ id, market: key, status: record.status, verdict: record.quorum?.outcome ?? null,
      selectedReceiptSha256: commitment?.replay.receiptSha256 ?? null, reports: signedReports, closeSignature, closeSlot: record.finalSlot,
      wallets: { yes: walletResult(0, market.yesWallet, yesStake), no: walletResult(1, market.noWallet, noStake) },
      makerFundingFeeLamports: 2n * feePerSignature, relayerCloseFeeLamports: closeFee, retainedRentLamports: balance(key) });
  }
  assert.equal(submissions, 14);
  console.log(stringify({
    format: 'foundra-aura/noaa-correction-rehearsal/v1', runtime: 'local LiteSVM', evidence: 'synthetic', unit: 'test lamports',
    program: PROOF_MARKET_PROGRAM, programSha256: PROOF_MARKET_BINARY_SHA256, eventId: event.id,
    rule: event.rule, eventTermsSha256, wagerTermsSha256,
    editions: Object.fromEntries(Object.entries(editions).map(([name, edition]) => [name, edition.replay])),
    results,
  }));
} finally {
  await rm(scratch, { recursive: true, force: true });
}
