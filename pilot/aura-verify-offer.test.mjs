import assert from 'node:assert/strict';
import { createHash } from 'node:crypto';
import { readFileSync } from 'node:fs';
import { test } from 'node:test';
import * as sdk from '@solana/kit';
import { getBoardWagerEvent, makeBoardWagerTerms, readBoardWagerTerms } from './aura-board-wager.mjs';
import { createMarketChain, readMarketInvite, shareMarketInvite } from './aura-market-chain.js';
import { PROOF_MARKET_BINARY_SHA256, PROOF_MARKET_PROGRAM } from './aura-market-deployment.js';
import { upcomingTerms, upcomingTermsSha256 } from './aura-upcoming-evidence.mjs';
import { createOfferVerifier } from './aura-verify-offer.mjs';
import { DEVNET_GENESIS } from './direct-chain.js';

const weather = getBoardWagerEvent('anchorage-panc-temperature-2026-12-14');
const now = Date.parse(weather.closesAt) - 30 * 60_000;
const slot = 530_800_000;
const loader = 'BPFLoaderUpgradeab1e11111111111111111111111';
const [programData] = await sdk.getProgramDerivedAddress({ programAddress: loader,
  seeds: [sdk.getAddressEncoder().encode(PROOF_MARKET_PROGRAM)] });
const blockhash = sdk.getBase58Decoder().decode(new Uint8Array(32).fill(12));
const fee = 10_000;
const rent = 3_888_000;
const elf = readFileSync(new URL('../build/aura-proof-market.so', import.meta.url));
const programAccount = Buffer.alloc(36);
programAccount.writeUInt32LE(2);
programAccount.set(sdk.getAddressEncoder().encode(programData), 4);
const executableData = Buffer.concat([Buffer.alloc(45), elf]);
executableData.writeUInt32LE(3);
const hash = data => createHash('sha256').update(data).digest('hex');
const [maker, recipient, ...publishers] = await Promise.all(Array.from({ length: 5 }, () => sdk.generateKeyPairSigner()));

function chainFixture({ network = DEVNET_GENESIS, blockhashValid = true, recheckSlot = slot, quotedFee = fee } = {}) {
  const calls = [];
  let accountReads = 0;
  const request = async (method, params) => {
    calls.push(method);
    const context = { slot };
    switch (method) {
      case 'getGenesisHash': return network;
      case 'getSlot': return slot;
      case 'getAccountInfo': {
        if (params[0] === PROOF_MARKET_PROGRAM) {
          return { context, value: { owner: loader, executable: true, data: [programAccount.toString('base64'), 'base64'] } };
        }
        if (params[0] === programData) {
          return { context, value: { owner: loader, executable: false, data: [executableData.toString('base64'), 'base64'] } };
        }
        return { context: ++accountReads > 1 ? { slot: recheckSlot } : context, value: null };
      }
      case 'getMinimumBalanceForRentExemption': return rent;
      case 'getLatestBlockhash': return { value: { blockhash, lastValidBlockHeight: 100_000 } };
      case 'isBlockhashValid':
        assert.equal(params[0], blockhash);
        return { context, value: blockhashValid };
      case 'getFeeForMessage': return { context, value: quotedFee };
      default: assert.fail(`Unexpected devnet method ${method}`);
    }
  };
  return { calls, request };
}

async function inviteWithApproval(publicQuote) {
  const { request } = chainFixture();
  const chain = createMarketChain(PROOF_MARKET_PROGRAM, request, PROOF_MARKET_BINARY_SHA256, { now: () => now, sdk });
  const invite = await chain.makeInvite({ termsDocument: await makeBoardWagerTerms(weather, { publicQuote }),
    yesWallet: maker.address, noWallet: recipient.address, publishers: publishers.map(pub => pub.address),
    yesStake: 120_000n, noStake: 280_000n });
  const market = await chain.review(invite);
  const approval = await chain.approve(market, await chain.quote(market), async transaction => {
    const [signature] = await maker.signTransactions([transaction]);
    return { ...transaction, signatures: { ...transaction.signatures, ...signature } };
  }, true);
  return { chain, invite, market, approval };
}

function decode(approval) {
  return sdk.getTransactionDecoder().decode(Buffer.from(approval.transaction, 'base64'));
}

async function withoutRpc(callback) {
  const calls = [];
  const request = async method => { calls.push(method); assert.fail(`Unexpected RPC ${method}`); };
  await callback(createOfferVerifier({ request, now: () => now }));
  assert.deepEqual(calls, []);
}

test('canonical private terms bytes and signed invitation behavior remain compatible', async () => {
  const eventTermsSha256 = await upcomingTermsSha256(weather);
  const legacyDocument = JSON.stringify({ format: 'foundra-aura/board-wager/v1', event: upcomingTerms(weather),
    eventTermsSha256, pricing: { version: 1, mode: 'custom' } });
  assert.equal(await makeBoardWagerTerms(weather), legacyDocument);
  assert.equal(await makeBoardWagerTerms(weather, { publicQuote: false }), legacyDocument);
  assert.deepEqual(await readBoardWagerTerms(legacyDocument), { event: weather, termsSha256: eventTermsSha256 });
  const authorized = await makeBoardWagerTerms(weather, { publicQuote: true });
  assert.equal(authorized, legacyDocument.slice(0, -1) + ',"publicQuote":true}');
  assert.deepEqual(await readBoardWagerTerms(authorized), { event: weather, termsSha256: eventTermsSha256, publicQuote: true });
  for (const suffix of [',"publicQuote":false}', ',"publicQuote":"true"}', ',"publicQuote":null}']) {
    await assert.rejects(readBoardWagerTerms(legacyDocument.slice(0, -1) + suffix), /canonical/);
  }
  await assert.rejects(makeBoardWagerTerms(weather, { publicQuote: 'true' }), /boolean/);
  const { chain, invite, approval } = await inviteWithApproval(false);
  const shared = readMarketInvite(shareMarketInvite('https://example.invalid/markets/', invite, approval));
  assert.equal(shared.invite.termsDocument, legacyDocument);
  assert.equal((await chain.inspectOffer(await chain.review(shared.invite), shared.approval)).status, 'ready');
  await withoutRpc(async verify => {
    await assert.rejects(verify({ ...invite, publicQuote: true }, { ...approval, publicQuote: true }), /did not authorize/);
  });
});

test('checks the pinned devnet opening and hashes the original maker-signed wire', async () => {
  assert.equal(hash(elf), PROOF_MARKET_BINARY_SHA256);
  assert.equal(globalThis.solanaWeb3, undefined);
  const { invite, approval } = await inviteWithApproval(true);
  const fixture = chainFixture();
  const verify = createOfferVerifier({ request: fixture.request, now: () => now });
  const expected = {
    eventId: weather.id, eventTermsSha256: await upcomingTermsSha256(weather), yesStake: '120000', noStake: '280000',
    maker: maker.address, approvalId: hash(Buffer.from(approval.transaction, 'base64')), closesAt: weather.closesAt,
  };
  assert.deepEqual(await verify(invite, approval), expected);
  assert.deepEqual(fixture.calls, ['getGenesisHash', 'getAccountInfo', 'getAccountInfo', 'getAccountInfo',
    'isBlockhashValid', 'getMinimumBalanceForRentExemption', 'getFeeForMessage', 'getAccountInfo']);
  const normalized = { ...approval, transaction: '\n' + approval.transaction,
    quote: { ...approval.quote, lastValidBlockHeight: '100001', ignored: 'caller data' } };
  assert.deepEqual(await verify({ ...invite, ignored: 'caller data' }, normalized), expected);
});

test('rejects signature tampering, private-to-public conversion and ambiguous wire before RPC', async () => {
  const publicOffer = await inviteWithApproval(true);
  const privateOffer = await inviteWithApproval(false);
  const { invite, approval } = publicOffer;
  const transaction = decode(approval);
  const flipped = Uint8Array.from(transaction.signatures[maker.address]);
  flipped[0] ^= 1;
  const withMaker = signature => ({ ...approval, transaction: sdk.getBase64EncodedWireTransaction({ ...transaction,
    signatures: { ...transaction.signatures, [maker.address]: signature } }) });
  await withoutRpc(async verify => {
    await assert.rejects(verify(invite, withMaker(flipped)), /Invalid approval/);
    await assert.rejects(verify(invite, withMaker(null)), /Invalid approval/);
    await assert.rejects(verify(invite, withMaker(decode(privateOffer.approval).signatures[maker.address])), /Invalid approval/);
    await assert.rejects(verify({ ...privateOffer.invite, termsDocument: invite.termsDocument }, privateOffer.approval));
    const extraByte = Buffer.concat([Buffer.from(approval.transaction, 'base64'), Buffer.from([1])]).toString('base64');
    await assert.rejects(verify(invite, { ...approval, transaction: extraByte }));
  });
});

test('rejects the UTC close without RPC, devnet mismatch, stale blockhash, elapsed slots and changed fee', async () => {
  const { invite, approval } = await inviteWithApproval(true);
  const closed = chainFixture();
  const verifyClosed = createOfferVerifier({ request: closed.request, now: () => Date.parse(weather.closesAt) });
  await assert.rejects(verifyClosed(invite, approval), /board pick is closed/);
  assert.deepEqual(closed.calls, []);
  const wrongNet = chainFixture({ network: 'not devnet' });
  await assert.rejects(createOfferVerifier({ request: wrongNet.request, now: () => now })(invite, approval), /identify as Solana devnet/);
  assert.deepEqual(wrongNet.calls, ['getGenesisHash']);
  for (const [options, expected] of [
    [{ blockhashValid: false }, /wallet signature expired/],
    [{ recheckSlot: Number(invite.acceptBy) }, /offer expired/],
    [{ quotedFee: fee + 1 }, /quote changed/],
  ]) {
    const { request } = chainFixture(options);
    await assert.rejects(createOfferVerifier({ request, now: () => now })(invite, approval), expected);
  }
});
