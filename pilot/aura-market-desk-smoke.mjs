import assert from 'node:assert/strict';
import { createHash } from 'node:crypto';
import { readFileSync } from 'node:fs';
import * as sdk from '@solana/kit';
import { FailedTransactionMetadata, LiteSVM } from 'litesvm';
import { createAuraProofMarketCodec } from '../aura-proof-market-codec.mjs';
import worker from './aura-market-worker.mjs';
import { liveChallenges, readLiveChallenge } from './aura-live-challenges.js';
import { draftFromPost, marketTerms, previewBlockQuestion, readBlockTerms, templates } from './aura-market-catalog.js';
import { quoteSettlementStep, runSettlementStep } from './aura-settlement-step.mjs';
import { wagerPricing } from './aura-moneyline.js';
import { boardWagerDeadlines, getBoardWagerEvent, makeBoardWagerTerms } from './aura-board-wager.mjs';
import { createUpcomingEvidence } from './aura-upcoming-evidence.mjs';

const builtOracle = readFileSync(new URL('../build/direct-site/oracle/index.html', import.meta.url), 'utf8');
const builtOracleStyle = readFileSync(new URL('../build/direct-site/oracle/style.css', import.meta.url), 'utf8');
assert.match(builtOracle, /Verified historical record/);
assert.match(builtOracle, /id='evaluator-status'/);
assert.match(builtOracle, /Finalized devnet deployment/);
assert.match(builtOracle, /Finalized deployment slot<\/dt><dd>530789441<\/dd>/);
assert.match(builtOracle, /Verified evaluator ELF SHA-256/);
assert.match(builtOracle, /Unsigned devnet simulation at slot 530789443 returned Yes and used 131 compute units/);
assert.match(builtOracle, /href='\/oracle\/style\.css'/);
assert.doesNotMatch(builtOracle, /<script\b|<style\b/i);
assert.equal(builtOracleStyle, readFileSync(new URL('./oracle/style.css', import.meta.url), 'utf8'));
const builtMarkets = readFileSync(new URL('../build/direct-site/markets/index.html', import.meta.url), 'utf8');
assert.match(builtMarkets, /href="\/oracle\/"/);
assert.match(builtMarkets, /Test SOL only · No cash value or prizes/);
const demo = JSON.parse(readFileSync(new URL('../build/direct-site/markets/receipts/foundra-devnet-demo.json', import.meta.url), 'utf8'));
assert.equal(demo.network, 'solana:devnet');
assert.equal(demo.verification.status, 'paid-yes');
assert.match(builtMarkets, /Foundra demo · Solana devnet/);
assert.ok(builtMarkets.includes(`data-market="${demo.verification.market}"`));
assert.equal(demo.verification.payoutsLamports.yes, '400000');
assert.match(builtMarkets, /Yes received 0\.0004 test SOL/);
assert.ok(builtMarkets.includes(`the finalized Solana block held ${demo.verification.source.count} transactions`));
assert.ok(builtMarkets.includes(`https://explorer.solana.com/tx/${demo.verification.close.signature}?cluster=devnet`));
assert.equal(createHash('sha256').update(demo.evidenceDocument).digest('hex'), demo.verification.evidenceSha256);
for (const version of [1, 2]) {
  const name = `aura-noaa-correction-v${version}.tgz`;
  const asset = new URL(`../build/direct-site/markets/replay/${name}`, import.meta.url);
  const hash = createHash('sha256').update(readFileSync(asset)).digest('hex');
  assert.equal(readFileSync(new URL(asset.href + '.sha256'), 'utf8'), `${hash}  ${name}\n`);
  if (version === 1) assert.equal(hash, '7eb7a5eddc0269fa016d0c3b54ee9f0beb5228d26554d9e883657845907df582');
}
assert.match(builtMarkets, /id="noaa-correction"[^]*Simulation · Test SOL only/);
assert.ok(builtMarkets.includes('--package=https://markets.foundraaura.com/markets/replay/aura-noaa-correction-v2.tgz -- aura-noaa-correction'));
const guide = JSON.parse(readFileSync(new URL('../build/direct-site/methodology/agent-guide.json', import.meta.url), 'utf8'));
assert.equal(guide.network, 'solana:devnet');
assert.deepEqual(guide.valuePolicy, {
  redeemable: false, realMoneyDeposits: false, realMoneyEntryFees: false, prizes: false, cashouts: false,
});

globalThis.solanaWeb3 = sdk;
const { createMarketChain, documentChecks, shareMarketInvite, readMarketInvite } =
  await import('../build/direct-site/markets/aura-market-chain.js');
const { CHAIN, signInWallet } = await import('./direct-wire.js');
const { createDirectChain } = await import('../build/direct-site/direct/direct-chain.js');

const original = 'I’ll bet you that the first finalized block has at least two transactions.';
const xPost = draftFromPost(original);
assert.deepEqual(xPost, { original, question: 'The first finalized block has at least two transactions?' });
assert.equal(templates.length, 7);
const pin = { version: 1, source: 'legacy-source', id: '101', rulesSha256: '01'.repeat(32) };
const pricing = wagerPricing(pin, { kind: 'indication', yesBps: 6000, observedAt: '2026-12-07T10:00:00.000Z' }, 120_000n, 280_000n);
assert.equal(pricing.mode, 'override');
const terms = marketTerms(templates[0], xPost.question, 'Two transactions in the first finalized block', xPost, pin, pricing);
assert.equal(JSON.parse(terms).xPost.original, original);
assert.equal(JSON.parse(terms).question, xPost.question);
const postTerms = marketTerms(templates.at(-1), xPost.question, 'The evidence both wallets agreed to');
assert.equal(JSON.parse(postTerms).question, xPost.question);
assert.equal(JSON.parse(postTerms).xPost, undefined);

const [program, yes, no, relayer, ...publishers] = await Promise.all(Array.from({ length: 7 }, () => sdk.generateKeyPairSigner()));
const svm = new LiteSVM().withSigverify(true);
svm.addProgram(program.address, readFileSync(new URL('../build/aura-proof-market.so', import.meta.url)));
for (const signer of [yes, no, relayer, ...publishers]) svm.airdrop(signer.address, sdk.lamports(100_000_000n));
const compiled = sdk.getCompiledTransactionMessageDecoder();
const transactionDecoder = sdk.getTransactionDecoder();
const calls = [];
const blockhash = sdk.getBase58Decoder().decode(new Uint8Array(32).fill(1));
const blockSignatures = [1, 2].map(byte => sdk.getBase58Decoder().decode(new Uint8Array(64).fill(byte)));
let blockCutoff;

function signerFor(signer) {
  const account = { address: signer.address, chains: [CHAIN] };
  const wallet = { features: { 'solana:signTransaction': {
    supportedTransactionVersions: [0],
    async signTransaction(input) {
      assert.equal(input.chain, CHAIN);
      const transaction = transactionDecoder.decode(input.transaction);
      const [signatures] = await signer.signTransactions([transaction]);
      return [{ signedTransaction: sdk.getTransactionEncoder().encode({ ...transaction,
        signatures: { ...transaction.signatures, ...signatures } }) }];
    },
  } } };
  return (transaction, key) => signInWallet(wallet, account, transaction, key);
}

async function request(method, params) {
  calls.push(method);
  const context = { slot: Number(svm.getClock().slot) };
  switch (method) {
    case 'getGenesisHash': return 'EtWTRABZaYq6iMfeYKouRu166VU2xqa1wcaWoxPkrZBG';
    case 'getSlot': return context.slot;
    case 'getBlocks': {
      assert.deepEqual(params, [blockCutoff, blockCutoff + 63, { commitment: 'finalized', minContextSlot: blockCutoff + 63 }]);
      return [blockCutoff + 2, blockCutoff + 3];
    }
    case 'getBlock': {
      assert.equal(params[0], blockCutoff + 2);
      assert.equal(params[1].commitment, 'finalized');
      assert.equal(params[1].transactionDetails, 'signatures');
      return { parentSlot: blockCutoff - 1, blockhash, signatures: blockSignatures };
    }
    case 'getAccountInfo': {
      const account = svm.getAccount(params[0]);
      return { context, value: account.exists ? { owner: account.programAddress, executable: account.executable, lamports: Number(svm.getBalance(params[0])),
        data: [Buffer.from(account.data).toString('base64'), 'base64'] } : null };
    }
    case 'getMinimumBalanceForRentExemption': return Number(svm.minimumBalanceForRentExemption(BigInt(params[0])));
    case 'getLatestBlockhash': return { value: { blockhash: svm.latestBlockhash(), lastValidBlockHeight: 100000 } };
    case 'isBlockhashValid': return { value: params[0] === svm.latestBlockhash() };
    case 'getFeeForMessage': return { value: 5_000 * compiled.decode(Buffer.from(params[0], 'base64')).header.numSignerAccounts };
    case 'sendTransaction': {
      assert.equal(params[1].skipPreflight, false);
      const transaction = transactionDecoder.decode(Buffer.from(params[0], 'base64'));
      const result = svm.sendTransaction(transaction);
      assert.ok(!(result instanceof FailedTransactionMetadata), result.toString());
      svm.expireBlockhash();
      return sdk.getSignatureFromTransaction(transaction);
    }
    default: throw new Error(`Unexpected devnet RPC method ${method}`);
  }
}

const chain = createMarketChain(program.address, request);
const invite = await chain.makeInvite({ termsDocument: terms, yesWallet: yes.address, noWallet: no.address,
  yesStake: 120_000n, noStake: 280_000n, acceptSlots: '10', observeSlots: '10', reportSlots: '20',
  publishers: publishers.map(publisher => publisher.address) });
const market = await chain.review(invite);
assert.equal(await chain.exportRecord(invite.market, { allowMissing: true }), null);
await assert.rejects(() => chain.exportRecord(invite.market), /finalized account/);
const quote = await chain.quote(market);
const mainnetCalls = [];
async function wrongNetwork(method) {
  mainnetCalls.push(method);
  assert.equal(method, 'getGenesisHash', 'A mainnet RPC must receive no transaction or quote request.');
  return '5eykt4UsFv8P8NJdTREpY1vzqKqZKvdp';
}
const wrongMarketChain = createMarketChain(program.address, wrongNetwork);
const wrongDirectChain = createDirectChain(wrongNetwork);
const unexpectedSign = () => assert.fail('Aura must not request a signature on mainnet.');
const wrongCluster = /must identify as Solana devnet/;
await assert.rejects(() => wrongMarketChain.approve(market, quote, unexpectedSign, true), wrongCluster);
await assert.rejects(() => wrongMarketChain.close(market.market, relayer.address, unexpectedSign), wrongCluster);
await assert.rejects(() => wrongDirectChain.terminal({
  terms: { record: market.market, sources: [] },
}, relayer.address, 'refund', unexpectedSign), wrongCluster);
assert.deepEqual(mainnetCalls, Array(3).fill('getGenesisHash'));
await assert.rejects(() => signInWallet({}, { address: yes.address, chains: ['solana:mainnet'] },
  undefined, yes.address), /Enable Solana devnet/);
await assert.rejects(() => chain.approve(market, quote, () => assert.fail('Yes must agree first.')), /Agree to the exact wager odds/);
await assert.rejects(() => chain.approve(market, quote, async transaction => ({ ...transaction, signatures: {} }), true),
  /Invalid approval for the reviewed transaction/);
const firstApproval = await chain.approve(market, quote, signerFor(yes), true);
await chain.checkOffer(market, firstApproval);
assert.equal((await chain.inspectOffer(market, firstApproval)).status, 'ready');
assert.ok(!calls.includes('sendTransaction'), 'Review must not send a transaction.');
svm.expireBlockhash();
assert.equal((await chain.inspectOffer(market, firstApproval)).status, 'signature-expired');
await assert.rejects(() => chain.checkOffer(market, firstApproval), /signature expired/);
await assert.rejects(() => chain.fund(market, firstApproval, () => assert.fail('Expired invites must not prompt a wallet.'), true),
  /signature expired/);
const approval = await chain.approve(market, quote, signerFor(yes), true);
assert.notEqual(approval.quote.blockhash, firstApproval.quote.blockhash);
assert.equal(approval.quote.market, invite.market);
assert.equal(approval.quote.fee, quote.fee);
assert.equal(approval.quote.rent, quote.rent);
const shared = readMarketInvite(shareMarketInvite('https://aura.example/markets/', invite, approval));
await assert.rejects(() => chain.review({ ...shared.invite, termsDocument: shared.invite.termsDocument + ' ' }));
const reviewed = await chain.review(shared.invite);
await assert.rejects(() => chain.fund(reviewed, shared.approval, () => assert.fail('No must agree first.')), /Agree to the exact wager odds/);
await assert.rejects(() => chain.fund(market, { ...shared.approval, quote: { ...approval.quote, fee: '0' } }, signerFor(no), true), /quote changed/);
await assert.rejects(() => chain.fund(reviewed, shared.approval, async (transaction, signer) => {
  const signed = await signerFor(no)(transaction, signer);
  return { ...signed, messageBytes: signed.messageBytes.slice(1) };
}, true), /signer changed the reviewed transaction/);
await chain.fund(reviewed, shared.approval, signerFor(no), true);
assert.equal(svm.getBalance(invite.market), BigInt(quote.rent) + 400_000n);
assert.equal((await chain.inspectOffer(reviewed, firstApproval)).status, 'funded',
  'A spent invite remains a verified way to recover its exact settlement terms.');
await assert.rejects(() => chain.inspectOffer(reviewed, { ...shared.approval, transaction: 'AA' }));
await assert.rejects(() => chain.checkOffer(market, shared.approval), /already funded/);
await assert.rejects(() => chain.close(invite.market, relayer.address, signerFor(relayer)), /after reporting ends/);
assert.equal((await runSettlementStep(chain, invite.market, () => assert.fail('The keeper must wait.'))).action, 'wait');

const evidence = new TextEncoder().encode('{"observation":"signed test observation"}');
svm.warpToSlot(market.cutoff);
for (const publisher of publishers.slice(0, 2)) {
  await chain.report(invite.market, publisher.address, 'yes', evidence, signerFor(publisher), terms);
}
svm.warpToSlot(market.reportBy);
const plan = await runSettlementStep(chain, invite.market);
assert.equal(plan.action, 'close-ready');
assert.deepEqual(plan.payoutLamports, { yes: '400000', no: '0' });
const quoteStart = calls.length;
const closePreview = await quoteSettlementStep(chain, invite.market, relayer.address);
assert.deepEqual(closePreview.closeQuote, {
  feePayer: relayer.address, requiredSigners: [relayer.address], networkFeeLamports: '5000',
  rentExemptMinimumLamports: quote.rent, retainedAfterPayoutLamports: quote.rent,
});
assert.deepEqual(closePreview.payoutLamports, plan.payoutLamports);
assert.ok(!calls.slice(quoteStart).includes('sendTransaction'));
const submission = await runSettlementStep(chain, invite.market, key => chain.close(key, relayer.address, signerFor(relayer)));
assert.equal(submission.action, 'submitted');
assert.ok(sdk.isSignature(submission.signature));
assert.equal((await runSettlementStep(chain, invite.market, () => assert.fail('The keeper must not close twice.'))).action, 'settled');
const snapshot = await chain.exportRecord(invite.market);
assert.equal((await chain.inspectOffer(reviewed, firstApproval)).status, 'funded');
assert.equal(snapshot.record.status, 'paid-yes');
assert.deepEqual(snapshot.record.payout, { yesAmount: 400_000n, noAmount: 0n });
assert.equal((await documentChecks(snapshot.record, terms)).complete, false);
assert.equal((await documentChecks(snapshot.record, terms, new Uint8Array([1]))).evidence, 'mismatch');
assert.deepEqual(await documentChecks(snapshot.record, terms, evidence), { terms: 'matched', evidence: 'matched', complete: true });
assert.equal(calls.filter(method => method === 'getGenesisHash').length, 1);
console.log('Wallet Standard signing rejected expired invites, funded with fresh signatures, recovered the signed terms, and closed in LiteSVM.');

const blockTemplate = templates[0];
assert.throws(() => marketTerms(blockTemplate, blockTemplate.question, 'twenty'), /whole transaction count/);
const overrideTitle = 'Did SOL close above one hundred dollars?';
const blockTerms = marketTerms(blockTemplate, overrideTitle, '2 transactions');
const writtenBlock = JSON.parse(blockTerms);
assert.equal(writtenBlock.question, 'Will the first finalized Solana devnet block in the 64-slot window starting at the cutoff include at least 2 transactions?');
assert.equal(writtenBlock.question, previewBlockQuestion('2 transactions'));
assert.match(previewBlockQuestion('1'), /1 transaction\?$/);
assert.equal(previewBlockQuestion('twenty'), blockTemplate.question);
assert.deepEqual(readBlockTerms(JSON.stringify({ ...writtenBlock, question: overrideTitle })), readBlockTerms(blockTerms));

const finalizedSlot = 10_000;
const listings = liveChallenges(finalizedSlot);
assert.equal(listings.length, 3);
assert.equal(new Set(listings.map(listing => listing.id)).size, 3);
assert.equal(new Set(listings.map(listing => listing.minimumTransactions)).size, 3);
for (const listing of listings) {
  assert.equal(listing.cutoff, 18_000);
  assert.equal(listing.acceptBy, listing.cutoff - 750);
  assert.equal(listing.reportBy, listing.cutoff + 2_250);
  assert.deepEqual(readLiveChallenge(listing.id), listing);
}
const challenge = listings[0];
const matchingTerms = minimum => marketTerms(blockTemplate, blockTemplate.question, String(minimum));
const makeChallenge = { challengeId: challenge.id, termsDocument: matchingTerms(challenge.minimumTransactions),
  yesWallet: reviewed.yesWallet, noWallet: reviewed.noWallet, publishers: reviewed.publishers,
  yesStake: reviewed.yesStake, noStake: reviewed.noStake, acceptSlots: '50', observeSlots: '10', reportSlots: '100' };
let confirmedSlot = finalizedSlot;
const challengeChain = createMarketChain(program.address, async (method, params) => {
  if (method === 'getGenesisHash') return 'EtWTRABZaYq6iMfeYKouRu166VU2xqa1wcaWoxPkrZBG';
  assert.equal(method, 'getSlot');
  assert.deepEqual(params, [{ commitment: 'confirmed' }]);
  return confirmedSlot;
});

for (const currentSlot of [finalizedSlot, challenge.acceptBy - 1]) {
  confirmedSlot = currentSlot;
  const fixed = await challengeChain.makeInvite(makeChallenge);
  const reviewedChallenge = await challengeChain.review(fixed);
  assert.deepEqual([reviewedChallenge.acceptBy, reviewedChallenge.cutoff, reviewedChallenge.reportBy],
    [challenge.acceptBy, challenge.cutoff, challenge.reportBy].map(BigInt));
  assert.equal(readBlockTerms(fixed.termsDocument).minimumTransactions, challenge.minimumTransactions);
  await assert.rejects(() => challengeChain.review({ ...fixed, cutoff: String(challenge.cutoff + 1) }),
    /changed the committed market terms|required PDA bump/);
}
const tamperedId = challenge.id + '-tampered';
assert.equal(readLiveChallenge(tamperedId), null);
await assert.rejects(() => challengeChain.makeInvite({ ...makeChallenge, challengeId: tamperedId }));
await assert.rejects(() => challengeChain.makeInvite({
  ...makeChallenge, termsDocument: matchingTerms(challenge.minimumTransactions + 1),
}));
const [futureChallenge] = liveChallenges(challenge.acceptBy);
assert.equal(futureChallenge.cutoff, challenge.cutoff + 9_000);
await assert.rejects(() => challengeChain.makeInvite({
  ...makeChallenge, challengeId: futureChallenge.id, termsDocument: matchingTerms(futureChallenge.minimumTransactions),
}));
confirmedSlot = challenge.acceptBy;
await assert.rejects(() => challengeChain.makeInvite(makeChallenge));
const unfixed = await challengeChain.makeInvite({ ...makeChallenge, challengeId: undefined });
assert.deepEqual([unfixed.acceptBy, unfixed.cutoff, unfixed.reportBy],
  [confirmedSlot + 50, confirmedSlot + 60, confirmedSlot + 160].map(String));
console.log('Live challenge listings fixed canonical deadlines and rejected mismatched, malformed, future, and expired rounds.');

const blockInvite = await chain.makeInvite({ termsDocument: blockTerms, yesWallet: reviewed.yesWallet, noWallet: reviewed.noWallet,
  publishers: reviewed.publishers, yesStake: reviewed.yesStake, noStake: reviewed.noStake,
  acceptSlots: '10', observeSlots: '10', reportSlots: '100' });
const blockMarket = await chain.review(blockInvite);
const blockApproval = await chain.approve(blockMarket, await chain.quote(blockMarket), signerFor(yes), true);
await chain.fund(blockMarket, blockApproval, signerFor(no), true);
const fundedBlock = await chain.read(blockInvite.market);
blockCutoff = Number(fundedBlock.cutoff);
const encoder = new TextEncoder();
await assert.rejects(() => chain.observeFinalizedBlock(fundedBlock, encoder.encode(blockTerms)), /window to finalize/);
svm.warpToSlot(fundedBlock.cutoff + 63n);
await assert.rejects(() => chain.observeFinalizedBlock(fundedBlock, encoder.encode(blockTerms + ' ')), /exact committed/);
const nativeEvidence = await chain.observeFinalizedBlock(fundedBlock, encoder.encode(blockTerms));
assert.equal(nativeEvidence.slot, blockCutoff + 2);
assert.equal(nativeEvidence.count, 2);
assert.equal(nativeEvidence.verdict, 'yes');
assert.match(JSON.parse(nativeEvidence.document).signaturesSha256, /^[a-f0-9]{64}$/);
await assert.rejects(() => chain.report(blockInvite.market, publishers[0].address, 'no', encoder.encode(nativeEvidence.document),
  () => assert.fail('A different verdict must not reach the signer.'), blockTerms), /verdict must match/);
await assert.rejects(() => chain.report(blockInvite.market, publishers[0].address, 'yes', encoder.encode(nativeEvidence.document + '\n'),
  () => assert.fail('Different evidence bytes must not reach the signer.'), blockTerms), /verdict must match/);
for (const publisher of publishers) {
  const report = await chain.observeFinalizedBlock(fundedBlock, encoder.encode(blockTerms));
  assert.deepEqual(report, nativeEvidence);
  await chain.report(blockInvite.market, publisher.address, report.verdict, encoder.encode(report.document), signerFor(publisher), blockTerms);
}
svm.warpToSlot(fundedBlock.reportBy);
await chain.close(blockInvite.market, relayer.address, signerFor(relayer));
const paidBlock = await chain.read(blockInvite.market);
assert.equal(paidBlock.status, 'paid-yes');
assert.deepEqual(paidBlock.reports.map(report => report.publisher), publishers.map(publisher => publisher.address));
assert.equal((await documentChecks(paidBlock, blockTerms, nativeEvidence.document)).complete, true);
console.log('Three distinct local test signers reproduced finalized block evidence and signed reports before a verified LiteSVM payout.');

const weather = getBoardWagerEvent('anchorage-panc-temperature-2026-12-14');
const closesAt = Date.parse(weather.closesAt);
const resolvesAt = Date.parse(weather.resolvesAfter);
const invitationTime = closesAt - 15 * 60_000;
let weatherNow = invitationTime;
const weatherChain = createMarketChain(program.address, request, undefined, { now: () => weatherNow });
const weatherTerms = await makeBoardWagerTerms(weather);
const weatherInput = { termsDocument: weatherTerms, yesWallet: yes.address, noWallet: no.address,
  publishers: publishers.map(publisher => publisher.address), yesStake: 120_000n, noStake: 280_000n };
await assert.rejects(() => weatherChain.makeInvite({ ...weatherInput, challengeId: challenge.id }), /fixed chain challenge/);
const weatherDeadlines = boardWagerDeadlines(weather, svm.getClock().slot, weatherNow);
const weatherInvite = await weatherChain.makeInvite({ ...weatherInput, acceptSlots: '1', observeSlots: '2', reportSlots: '3' });
const weatherMarket = await weatherChain.review(weatherInvite);
assert.equal(weatherMarket.boardWager.event.id, weather.id);
assert.equal(weatherMarket.acceptBy, weatherDeadlines.acceptBy);
assert.equal(weatherMarket.cutoff, weatherDeadlines.cutoff);
assert.equal(weatherMarket.reportBy, weatherDeadlines.reportBy);
const changedWeatherTerms = weatherTerms.replace(weather.sourceUrl, 'https://example.org');
await assert.rejects(() => weatherChain.makeInvite({ ...weatherInput, termsDocument: changedWeatherTerms }), /canonical public event/);
const forgedMarket = await createAuraProofMarketCodec(sdk).prepare({ ...weatherInput, ...weatherDeadlines,
  program: program.address, termsDocument: changedWeatherTerms });
await assert.rejects(() => weatherChain.review({ ...weatherInvite, market: forgedMarket.market,
  nonce: Buffer.from(forgedMarket.nonce).toString('base64'), termsDocument: changedWeatherTerms }), /canonical public event/);

const weatherQuote = await weatherChain.quote(weatherMarket);
const noWalletPrompt = () => assert.fail('Invalid board actions must not reach a wallet prompt.');
await assert.rejects(() => weatherChain.approve(weatherMarket, weatherQuote, async (...args) => {
  const signed = await signerFor(yes)(...args);
  weatherNow = closesAt;
  return signed;
}, true), /board pick is closed/);
await assert.rejects(() => weatherChain.quote(weatherMarket), /board pick is closed/);
await assert.rejects(() => weatherChain.approve(weatherMarket, weatherQuote, noWalletPrompt, true), /board pick is closed/);
weatherNow = invitationTime;
const weatherApproval = await weatherChain.approve(weatherMarket, weatherQuote, signerFor(yes), true);
const sendsBeforeWeather = calls.filter(method => method === 'sendTransaction').length;
await assert.rejects(() => weatherChain.fund(weatherMarket, weatherApproval, async (...args) => {
  const signed = await signerFor(no)(...args);
  weatherNow = closesAt;
  return signed;
}, true), /board pick is closed/);
await assert.rejects(() => weatherChain.fund(weatherMarket, weatherApproval, noWalletPrompt, true), /board pick is closed/);
assert.equal(calls.filter(method => method === 'sendTransaction').length, sendsBeforeWeather);
assert.equal(await weatherChain.exportRecord(weatherInvite.market, { allowMissing: true }), null);

weatherNow = invitationTime;
await weatherChain.fund(weatherMarket, weatherApproval, signerFor(no), true);
assert.equal(svm.getBalance(weatherInvite.market), BigInt(weatherQuote.rent) + 400_000n);
const refundInvite = await weatherChain.makeInvite(weatherInput);
const refundMarket = await weatherChain.review(refundInvite);
const refundApproval = await weatherChain.approve(refundMarket, await weatherChain.quote(refundMarket), signerFor(yes), true);
await weatherChain.fund(refundMarket, refundApproval, signerFor(no), true);
weatherNow = closesAt;
const reopened = await weatherChain.review(readMarketInvite(shareMarketInvite('https://aura.example/markets/',
  weatherInvite, weatherApproval)).invite);
assert.equal(reopened.termsDocument, weatherTerms);
assert.equal((await weatherChain.inspectOffer(reopened, weatherApproval)).status, 'funded');

// Synthetic source bytes exercise the published Anchorage event without claiming a real observation.
const syntheticWeather = encoder.encode(JSON.stringify({ type: 'Feature', id: weather.sourceUrl, properties: {
  station: weather.ruleData.stationUrl, timestamp: weather.ruleData.sourceTimestamp,
  rawMessage: 'PANC 142053Z M05/M07 RMK AO2 T10501072',
} }));
const weatherArchive = await createUpcomingEvidence(weather, syntheticWeather, new Date(resolvesAt).toISOString());
const originalReceipt = encoder.encode(JSON.stringify(weatherArchive, null, 2) + '\n');
const originalReceiptSha256 = createHash('sha256').update(originalReceipt).digest('hex');
assert.notEqual(originalReceiptSha256, weatherArchive.evidenceSha256);
weatherNow = resolvesAt;
await assert.rejects(() => weatherChain.report(weatherInvite.market, publishers[0].address, 'yes', originalReceipt,
  noWalletPrompt, weatherTerms), /outside its reporting window/);
svm.warpToSlot(weatherMarket.cutoff);
weatherNow = resolvesAt - 1;
await assert.rejects(() => weatherChain.report(weatherInvite.market, publishers[0].address, 'yes', originalReceipt,
  noWalletPrompt, weatherTerms), /waiting for its evidence window/);
weatherNow = resolvesAt;
const freshReporter = createMarketChain(program.address, request, undefined, { now: () => weatherNow });
await assert.rejects(() => freshReporter.report(weatherInvite.market, publishers[0].address, 'yes', originalReceipt,
  noWalletPrompt), /exact committed market terms/);
await assert.rejects(() => weatherChain.report(weatherInvite.market, publishers[0].address, 'yes', originalReceipt,
  noWalletPrompt, weatherTerms + '\n'), /exact committed market terms/);
await assert.rejects(() => weatherChain.report(weatherInvite.market, publishers[0].address, 'no', originalReceipt,
  noWalletPrompt, weatherTerms), /verdict must match/);
const alteredReceipt = encoder.encode(JSON.stringify({ ...weatherArchive, verdict: 'no' }));
await assert.rejects(() => weatherChain.report(weatherInvite.market, publishers[0].address, 'yes', alteredReceipt,
  noWalletPrompt, weatherTerms), /independent replay/);
const beforeReports = await weatherChain.read(weatherInvite.market);
assert.deepEqual(beforeReports.reports, []);
const exactTermsBytes = encoder.encode(weatherTerms);
for (const publisher of publishers.slice(0, 2)) {
  await weatherChain.report(weatherInvite.market, publisher.address, 'yes', originalReceipt, signerFor(publisher), exactTermsBytes);
}
const beforeWeatherClose = await weatherChain.read(weatherInvite.market);
assert.deepEqual(beforeWeatherClose.quorum.publishers, publishers.slice(0, 2).map(publisher => publisher.address));
assert.equal(Buffer.from(beforeWeatherClose.quorum.evidenceHash).toString('hex'), originalReceiptSha256);
weatherNow = Date.parse(weather.captureThrough) + 60 * 60_000;
svm.warpToSlot(weatherMarket.reportBy);
const yesBeforeClose = svm.getBalance(yes.address);
const noBeforeClose = svm.getBalance(no.address);
await weatherChain.close(weatherInvite.market, relayer.address, signerFor(relayer));
const settledWeather = await weatherChain.read(weatherInvite.market);
assert.equal(settledWeather.status, 'paid-yes');
assert.equal(svm.getBalance(yes.address) - yesBeforeClose, 400_000n);
assert.equal(svm.getBalance(no.address), noBeforeClose);
assert.equal(svm.getBalance(weatherInvite.market), BigInt(weatherQuote.rent));
assert.deepEqual(await documentChecks(settledWeather, exactTermsBytes, originalReceipt),
  { terms: 'matched', evidence: 'matched', complete: true });

svm.warpToSlot(refundMarket.reportBy);
const yesBeforeRefund = svm.getBalance(yes.address);
const noBeforeRefund = svm.getBalance(no.address);
await weatherChain.close(refundInvite.market, relayer.address, signerFor(relayer));
const refundedWeather = await weatherChain.read(refundInvite.market);
assert.equal(refundedWeather.status, 'refunded-no-quorum');
assert.equal(svm.getBalance(yes.address) - yesBeforeRefund, 120_000n);
assert.equal(svm.getBalance(no.address) - noBeforeRefund, 280_000n);
assert.equal(svm.getBalance(refundInvite.market), BigInt(refundApproval.quote.rent));
assert.deepEqual(await documentChecks(refundedWeather, exactTermsBytes), { terms: 'matched', evidence: 'no-quorum', complete: true });
console.log('The Anchorage board event used synthetic source bytes for typed invites, two signed reports, and verified LiteSVM payout and refund.');

const env = {
  ASSETS: { fetch: async () => new Response('market assets') },
  AURA_ENABLED_VENUES: 'legacy-source',
  X_BEARER_TOKEN: 'legacy-token',
  X_LOOKUP_LIMIT: { limit: () => assert.fail('Retired lookup cannot access a limiter.') },
  AURA_SPORTS_SCHEDULE: { get: () => assert.fail('Retired schedule cannot access a listing.') },
};
const base = 'https://aura.example';
assert.equal(await (await worker.fetch(new Request(`${base}/markets/`), env)).text(), 'market assets');
const oldFetch = globalThis.fetch;
try {
  globalThis.fetch = () => assert.fail('Retired routes cannot fetch.');
  for (const path of ['/api/market-feeds', '/api/market-evidence?source=legacy-source&id=101',
    '/api/x-post?id=12345', '/api/sports-schedule']) {
    assert.equal((await worker.fetch(new Request(base + path), env)).status, 410);
  }
} finally {
  globalThis.fetch = oldFetch;
}
console.log('Written drafts and retired public endpoints passed.');
