import assert from 'node:assert/strict';
import { createHash } from 'node:crypto';
import { readFile } from 'node:fs/promises';
import test from 'node:test';
import * as sdk from '@solana/kit';
import { FailedTransactionMetadata, LiteSVM } from 'litesvm';
import { discoverAnchorageMarket } from './aura-anchorage-discovery.mjs';
import { anchorageEventId, anchorageStart, runAnchorageSettlement } from './aura-anchorage-runner.mjs';
import { getBoardWagerEvent, makeBoardWagerTerms } from './aura-board-wager.mjs';
import { createMarketChain } from './aura-market-chain.js';
import { PROOF_MARKET_BINARY_SHA256, PROOF_MARKET_PROGRAM } from './aura-market-deployment.js';
import { createUpcomingEvidence } from './aura-upcoming-evidence.mjs';
import { DEVNET_GENESIS } from './direct-chain.js';

const event = getBoardWagerEvent(anchorageEventId);
const elf = await readFile(new URL('../build/aura-proof-market.so', import.meta.url));
const sha = value => createHash('sha256').update(value).digest('hex');
assert.equal(sha(elf), PROOF_MARKET_BINARY_SHA256);

const loader = 'BPFLoaderUpgradeab1e11111111111111111111111';
const transactionDecoder = sdk.getTransactionDecoder();
const messageDecoder = sdk.getCompiledTransactionMessageDecoder();
const addressEncoder = sdk.getAddressEncoder();
const base58 = sdk.getBase58Decoder();
const encode = value => new TextEncoder().encode(value);
const initialBalance = 100_000_000n;
const yesStake = 120_000n;
const noStake = 280_000n;
const archiveTime = anchorageStart + 60_000;

const observationTime = '2026-12-13T18:53:00Z';
const sourceBytes = encode(JSON.stringify([{
  icaoId: 'PANC', obsTime: Date.parse(observationTime) / 1_000, reportTime: '2026-12-13T18:54:00Z',
  metarType: 'METAR', rawOb: 'METAR PANC 131853Z AUTO 00000KT 10SM CLR M01/M04 A3001 RMK AO2 T10101040',
}]));
const archive = await createUpcomingEvidence(event, sourceBytes, new Date(archiveTime).toISOString());
assert.equal(archive.verdict, 'yes');
const archiveBytes = encode(JSON.stringify(archive, null, 2) + '\n');
const archiveDigest = sha(archiveBytes);

function memoryJournal() {
  let state;
  let bytes;
  return {
    async read() { return structuredClone(state); },
    async save(value) { state = structuredClone(value); },
    async archive() { return bytes && Uint8Array.from(bytes); },
    async saveArchive(value) { bytes = Uint8Array.from(value); },
  };
}

function archiveResponse(url, options) {
  assert.equal(url, 'https://markets.foundraaura.com/api/aura-upcoming-evidence?id=' + anchorageEventId);
  assert.equal(options.redirect, 'manual');
  return new Response(archiveBytes, { headers: { 'Content-Type': 'application/json' } });
}

function signTransaction(signer) {
  return async (transaction, payer) => {
    assert.equal(payer, signer.address);
    const [signatures] = await signer.signTransactions([transaction]);
    return { ...transaction, signatures: { ...transaction.signatures, ...signatures } };
  };
}

async function localWager() {
  const [maker, invitee, programData, ...keys] = await Promise.all(
    Array.from({ length: 6 }, () => sdk.generateKeyPairSigner()),
  );
  const reporters = keys.map(signer => signer.address);
  const svm = new LiteSVM().withSigverify(true);
  svm.addProgram(PROOF_MARKET_PROGRAM, elf);
  for (const signer of [maker, invitee, ...keys]) svm.airdrop(signer.address, sdk.lamports(initialBalance));
  svm.warpToSlot(1_000_000n);

  const journal = memoryJournal();
  const submissions = [];
  const signaturePrompts = [];
  const finalized = new Map();
  const loaderProgram = Buffer.concat([Buffer.from([2, 0, 0, 0]), Buffer.from(addressEncoder.encode(programData.address))]);
  const loaderData = Buffer.concat([Buffer.from([3, 0, 0, 0]), Buffer.alloc(41), elf]);
  const accountInfo = (owner, executable, data, lamports = 0) => ({ owner, executable, lamports,
    data: [Buffer.from(data).toString('base64'), 'base64'] });
  let now = Date.parse(event.closesAt) - 15 * 60_000;
  let market;
  let ongoing = false;
  let loseNextSubmission = false;
  let feeOverride;

  function accountFor(address) {
    if (address === PROOF_MARKET_PROGRAM) return accountInfo(loader, true, loaderProgram);
    if (address === programData.address) return accountInfo(loader, false, loaderData);
    const account = svm.getAccount(address);
    return account.exists ? accountInfo(account.programAddress, account.executable, account.data,
      Number(svm.getBalance(address))) : null;
  }

  async function request(method, params = []) {
    const slot = Number(svm.getClock().slot);
    const context = { slot };
    switch (method) {
      case 'getGenesisHash': return DEVNET_GENESIS;
      case 'getSlot': return slot;
      case 'getBlockHeight': return 1_000_000;
      case 'getAccountInfo': return { context, value: accountFor(params[0]) };
      case 'getBalance': return { context, value: Number(svm.getBalance(params[0])) };
      case 'getMinimumBalanceForRentExemption': return Number(svm.minimumBalanceForRentExemption(BigInt(params[0])));
      case 'getLatestBlockhash': return { value: { blockhash: svm.latestBlockhash(), lastValidBlockHeight: 1_000_150 } };
      case 'isBlockhashValid': return { value: params[0] === svm.latestBlockhash() };
      case 'getFeeForMessage': return { value: feeOverride ?? 5_000 * messageDecoder.decode(Buffer.from(params[0], 'base64')).header.numSignerAccounts };
      case 'getProgramAccounts': {
        assert.equal(params[0], PROOF_MARKET_PROGRAM);
        assert.equal(params[1].withContext, true);
        const account = accountFor(market.market);
        const bytes = Buffer.from(account.data[0], 'base64');
        const matching = params[1].filters.every(filter => {
          if (Object.hasOwn(filter, 'dataSize')) return bytes.length === filter.dataSize;
          const { offset, bytes: encoded, encoding } = filter.memcmp;
          assert.equal(encoding, 'base64');
          const wanted = Buffer.from(encoded, 'base64');
          return bytes.subarray(offset, offset + wanted.length).equals(wanted);
        });
        return { context, value: matching ? [{ pubkey: market.market, account }] : [] };
      }
      case 'getSignatureStatuses': return { value: params[0].map(signature => {
        const tx = finalized.get(signature);
        return tx ? { slot: tx.slot, confirmationStatus: 'finalized', err: null } : null;
      }) };
      case 'getSignaturesForAddress': return [...finalized].filter(([, tx]) => tx.transaction.message.accountKeys.includes(params[0]))
        .map(([signature, tx]) => ({ signature, slot: tx.slot, err: null }));
      case 'getTransaction': return finalized.get(params[0]) ?? null;
      case 'sendTransaction': {
        assert.equal(params[1].skipPreflight, false);
        const transaction = transactionDecoder.decode(Buffer.from(params[0], 'base64'));
        sdk.assertIsFullySignedTransaction(transaction);
        const signature = sdk.getSignatureFromTransaction(transaction);
        const message = messageDecoder.decode(transaction.messageBytes);
        const keys = message.staticAccounts;
        const fee = 5_000 * message.header.numSignerAccounts;
        if (ongoing) {
          const state = await journal.read();
          assert.ok(Object.values(state.attempts).some(attempts => attempts.some(item => item.signature === signature)),
            'The attempt must be persisted before submission');
          submissions.push({ signature, signer: keys[0], fee });
          if (loseNextSubmission) {
            loseNextSubmission = false;
            throw new Error('Synthetic uncertain RPC write response');
          }
        }
        const preBalances = keys.map(key => Number(svm.getBalance(key) ?? 0n));
        const result = svm.sendTransaction(transaction);
        assert.ok(!(result instanceof FailedTransactionMetadata), result.toString());
        const postBalances = keys.map(key => Number(svm.getBalance(key) ?? 0n));
        finalized.set(signature, { slot, meta: { fee, err: null, preBalances, postBalances }, transaction: {
          signatures: Object.values(transaction.signatures).map(value => base58.decode(value)),
          message: { accountKeys: keys, instructions: message.instructions.map(instruction => ({
            programIdIndex: instruction.programAddressIndex, accounts: instruction.accountIndices,
            data: base58.decode(instruction.data),
          })) },
        } });
        return signature;
      }
      default: throw new Error(`Unexpected fixture RPC: ${method}`);
    }
  }

  const liveChain = createMarketChain(PROOF_MARKET_PROGRAM, request, PROOF_MARKET_BINARY_SHA256, { sdk, now: () => now });
  const terms = await makeBoardWagerTerms(event);
  const invite = await liveChain.makeInvite({ termsDocument: terms, yesWallet: maker.address, noWallet: invitee.address,
    publishers: reporters, yesStake, noStake });
  market = await liveChain.review(invite);
  const quote = await liveChain.quote(market);
  const approval = await liveChain.approve(market, quote, signTransaction(maker), true);
  await liveChain.fund(market, approval, signTransaction(invitee), true);
  const rent = BigInt(quote.rent);
  assert.equal(svm.getBalance(market.market), rent + yesStake + noStake);

  const prepareOnly = createMarketChain(PROOF_MARKET_PROGRAM, (method, params) => {
    if (method !== 'sendTransaction') return request(method, params);
    return sdk.getSignatureFromTransaction(transactionDecoder.decode(Buffer.from(params[0], 'base64')));
  }, PROOF_MARKET_BINARY_SHA256, { sdk, now: () => now });
  ongoing = true;
  now = archiveTime;
  svm.warpToSlot(market.cutoff);
  const run = () => runAnchorageSettlement({ now, journal, discover: discoverAnchorageMarket,
    chain: { ...prepareOnly, mode: 'prepare-only' }, request, sdk, fetchEvidence: archiveResponse, reporters,
    loadSigners: async () => keys.map(key => ({ address: key.address, async signTransactions(transactions) {
      signaturePrompts.push(key.address);
      return key.signTransactions(transactions);
    } })),
  });
  return { run, journal, submissions, signaturePrompts, keys, reporters, market, liveChain, rent,
    balance: address => svm.getBalance(address), loseResponse: () => { loseNextSubmission = true; },
    fakeFee: amount => { feeOverride = amount; },
    warpToClose: () => { svm.warpToSlot(market.reportBy); now = Date.parse(event.captureThrough) + 60 * 60_000; },
    async postCompetingReport(bytes) {
      ongoing = false;
      try {
        return await liveChain.report(market.market, keys[0].address, 'yes', bytes, signTransaction(keys[0]), terms);
      } finally {
        ongoing = true;
      }
    },
  };
}

test('the pinned NOAA archive drives exactly two landed reports and one capped LiteSVM payout', async () => {
  const fixture = await localWager();
  const { run, market, reporters, submissions, signaturePrompts, balance, rent } = fixture;
  const winnerBefore = balance(market.yesWallet);
  const loserBefore = balance(market.noWallet);
  const firstReporterBefore = balance(reporters[0]);
  const secondReporterBefore = balance(reporters[1]);
  assert.deepEqual(await run(), { status: 'submitted', step: 'report-1', market: market.market });
  assert.deepEqual(await run(), { status: 'submitted', step: 'report-2', market: market.market });
  const before = await fixture.liveChain.read(market.market);
  assert.deepEqual(before.reports.map(report => report.publisher), reporters.slice(0, 2));
  assert.equal(Buffer.from(before.quorum.evidenceHash).toString('hex'), archiveDigest);
  assert.equal(before.quorum.outcome, 'yes');
  assert.deepEqual(await run(), { status: 'awaiting-close-window', market: market.market });
  fixture.warpToClose();
  fixture.fakeFee(5_001);
  await assert.rejects(run, /fee differs from the devnet cap/);
  assert.deepEqual(signaturePrompts, reporters.slice(0, 2));
  assert.equal(submissions.length, 2);
  fixture.fakeFee(undefined);
  assert.deepEqual(await run(), { status: 'submitted', step: 'close', market: market.market });
  const closed = await run();
  assert.equal(closed.status, 'verified-payout');
  assert.equal(closed.receipt.closeSignature, submissions[2].signature);
  assert.equal(closed.receipt.evidenceSha256, archiveDigest);
  assert.deepEqual(closed.receipt.payoutLamports, { yes: '400000', no: '0' });
  assert.equal(closed.receipt.retainedLamports, Number(rent));
  assert.equal(closed.receipt.networkFeeLamports, 5_000);
  assert.equal(balance(market.yesWallet) - winnerBefore, yesStake + noStake);
  assert.equal(balance(market.noWallet), loserBefore);
  assert.equal(balance(market.market), rent);
  assert.equal(firstReporterBefore - balance(reporters[0]), 10_000n);
  assert.equal(secondReporterBefore - balance(reporters[1]), 5_000n);
  assert.equal(new Set(submissions.map(submission => submission.signature)).size, 3);
  assert.deepEqual(signaturePrompts, [reporters[0], reporters[1], reporters[0]]);
  assert.ok(submissions.every(submission => submission.fee === 5_000));
  assert.deepEqual(await run(), closed);
  assert.equal(submissions.length, 3);
});

test('missing and ambiguous markets cannot load signers or submit', async () => {
  const journal = memoryJournal();
  const deny = () => assert.fail('This status must never reach a signer, chain mutation, or RPC request.');
  const safe = { now: archiveTime, journal, request: deny, loadSigners: deny, sdk };
  const missing = await runAnchorageSettlement({ ...safe, discover: deny,
    fetchEvidence: async () => new Response(null, { status: 404 }) });
  assert.deepEqual(missing, { status: 'awaiting-archive' });
  for (const [result, status] of [['none', 'no-funded-market'], ['ambiguous', 'ambiguous-markets']]) {
    assert.deepEqual(await runAnchorageSettlement({ ...safe, discover: async () => ({ status: result }),
      fetchEvidence: archiveResponse }), { status });
  }
  assert.equal(await journal.read(), undefined);
  assert.equal(await journal.archive(), undefined);
});

test('uncertain first submission persists its signature and does not sign or submit again while live', async () => {
  const { run, journal, submissions, signaturePrompts, market, reporters, loseResponse } = await localWager();
  loseResponse();
  await assert.rejects(run, /uncertain RPC write response/);
  const state = await journal.read();
  assert.equal(state.attempts['report-1'][0].signature, submissions[0].signature);
  for (let attempt = 0; attempt < 2; attempt++) {
    assert.deepEqual(await run(), { status: 'awaiting-finality', step: 'report-1', market: market.market });
  }
  assert.deepEqual(signaturePrompts, [reporters[0]]);
  assert.equal(submissions.length, 1);
  assert.deepEqual(await journal.read(), state);
});

test('a different archive envelope digest stops the next reporter before signing', async () => {
  const { run, journal, submissions, signaturePrompts } = await localWager();
  assert.equal((await run()).step, 'report-1');
  await journal.saveArchive(encode(JSON.stringify(archive)));
  await assert.rejects(run, /archived evidence differs from the pinned replay/);
  assert.equal(signaturePrompts.length, 1);
  assert.equal(submissions.length, 1);
});

test('an already-finalized report for a different digest freezes managed reporting', async () => {
  const fixture = await localWager();
  const alternateEnvelope = encode(JSON.stringify(archive));
  assert.notEqual(sha(alternateEnvelope), archiveDigest);
  await fixture.postCompetingReport(alternateEnvelope);
  const record = await fixture.liveChain.read(fixture.market.market);
  assert.equal(record.reports.length, 1);
  assert.equal(Buffer.from(record.reports[0].evidenceHash).toString('hex'), sha(alternateEnvelope));
  assert.deepEqual(await fixture.run(), { status: 'conflicting-reporter', market: fixture.market.market });
  assert.deepEqual(fixture.signaturePrompts, []);
  assert.deepEqual(fixture.submissions, []);
});
