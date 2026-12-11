import assert from 'node:assert/strict';
import { readFileSync } from 'node:fs';
import * as sdk from '@solana/kit';
import { FailedTransactionMetadata, LiteSVM } from 'litesvm';
import worker from './aura-market-worker.mjs';
import { liveChallenges, readLiveChallenge } from './aura-live-challenges.js';
import { draftFromPost, marketTerms, parseXPostId, previewBlockQuestion, readBlockTerms, templates } from './aura-market-catalog.js';
import { quoteSettlementStep, runSettlementStep } from './aura-settlement-step.mjs';
import { wagerPricing } from './aura-moneyline.js';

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
assert.equal(parseXPostId('https://x.com/example/status/2129588331365150905?s=46'), '2129588331365150905');
assert.throws(() => parseXPostId('https://x.com.evil.example/example/status/2129588331365150905'), /public X post/);
assert.equal(templates.length, 7);
const pin = { version: 1, source: 'polymarket', id: '101', rulesSha256: '01'.repeat(32) };
const pricing = wagerPricing(pin, { kind: 'indication', yesBps: 6000, observedAt: '2026-12-07T10:00:00.000Z' }, 120_000n, 280_000n);
assert.equal(pricing.mode, 'override');
const terms = marketTerms(templates[0], xPost.question, 'Two transactions in the first finalized block', xPost, pin, pricing);
assert.equal(JSON.parse(terms).xPost.original, original);
assert.equal(JSON.parse(terms).question, xPost.question);
const postTerms = marketTerms(templates.at(-1), xPost.question, 'The evidence both wallets agreed to', xPost);
assert.equal(JSON.parse(postTerms).question, xPost.question);
assert.equal(JSON.parse(postTerms).xPost.original, original);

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
for (const publisher of publishers.slice(0, 2)) await chain.report(invite.market, publisher.address, 'yes', evidence, signerFor(publisher));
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
for (const publisher of publishers) {
  const report = await chain.observeFinalizedBlock(fundedBlock, encoder.encode(blockTerms));
  assert.deepEqual(report, nativeEvidence);
  await chain.report(blockInvite.market, publisher.address, report.verdict, encoder.encode(report.document), signerFor(publisher));
}
svm.warpToSlot(fundedBlock.reportBy);
await chain.close(blockInvite.market, relayer.address, signerFor(relayer));
const paidBlock = await chain.read(blockInvite.market);
assert.equal(paidBlock.status, 'paid-yes');
assert.deepEqual(paidBlock.reports.map(report => report.publisher), publishers.map(publisher => publisher.address));
assert.equal((await documentChecks(paidBlock, blockTerms, nativeEvidence.document)).complete, true);
console.log('Three distinct local test signers reproduced finalized block evidence and signed reports before a verified LiteSVM payout.');

const env = { ASSETS: { fetch: async () => new Response('market assets') } };
const base = 'https://aura.example';
const postId = '2129588331365150905';
const lookup = () => new Request(`${base}/api/x-post?id=${postId}`);
assert.equal(await (await worker.fetch(new Request(`${base}/markets/`), env)).text(), 'market assets');
assert.equal((await worker.fetch(lookup(), env)).status, 503);
assert.equal((await worker.fetch(new Request(`${base}/api/x-post?id=other`), env)).status, 400);
const lookupEnv = { ...env, X_BEARER_TOKEN: 'test-token', X_LOOKUP_LIMIT: { limit: async () => ({ success: false }) } };
assert.equal((await worker.fetch(lookup(), lookupEnv)).status, 429);
const oldFetch = globalThis.fetch;
const oldCaches = globalThis.caches;
try {
  let cached;
  let count = 0;
  globalThis.caches = { default: { match: async () => cached?.clone(), put: async (_, response) => { cached = response; } } };
  globalThis.fetch = async (url, options) => {
    count += 1;
    assert.equal(url, `https://api.x.com/2/tweets/${postId}?tweet.fields=note_tweet`);
    assert.equal(options.headers.authorization, 'Bearer test-token');
    return Response.json({ data: { id: postId, text: 'short', note_tweet: { text: original } } });
  };
  lookupEnv.X_LOOKUP_LIMIT.limit = async () => ({ success: true });
  for (let index = 0; index < 2; index += 1) {
    const response = await worker.fetch(lookup(), lookupEnv);
    assert.deepEqual(await response.json(), { id: postId, text: original });
  }
  assert.equal(count, 1);
} finally {
  globalThis.fetch = oldFetch;
  globalThis.caches = oldCaches;
}
console.log('X post drafts, input validation, cached lookup, and rate limits passed.');
