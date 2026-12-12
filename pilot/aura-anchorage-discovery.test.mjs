import assert from 'node:assert/strict';
import { readFile } from 'node:fs/promises';
import test from 'node:test';
import * as sdk from '@solana/addresses';
import { AURA_PROOF_MARKET_SIZE, createAuraProofMarketCodec } from '../aura-proof-market-codec.mjs';
import { anchorageEventId, discoverAnchorageMarket } from './aura-anchorage-discovery.mjs';
import { boardWagerDeadlines, getBoardWagerEvent, makeBoardWagerTerms } from './aura-board-wager.mjs';
import { PROOF_MARKET_PROGRAM } from './aura-market-deployment.js';
import { auraDevnetGenesis } from './aura-published-feed.mjs';

const codec = createAuraProofMarketCodec(sdk);
const encoder = sdk.getAddressEncoder();
const namedAddress = byte => sdk.getAddressDecoder().decode(new Uint8Array(32).fill(byte));
const reporters = [1, 2, 3].map(namedAddress);
const [yesWallet, noWallet] = [4, 5].map(namedAddress);
const event = getBoardWagerEvent(anchorageEventId);
const now = Date.parse(event.resolvesAfter);
const creation = now - 78_412_297;
const deadlines = boardWagerDeadlines(event, 532_000_000n, creation);
const observedSlot = Number(deadlines.reportBy) + 5;
const fixture = JSON.parse(await readFile(new URL('../fixtures/aura-market-example-devnet.json', import.meta.url), 'utf8'));
const programAccounts = new Map(fixture.records.filter(row => row.method === 'getAccountInfo')
  .map(row => [row.params[0], row.result.value]));

async function marketAccount({ publicQuote = false, seed = 10, settled = false,
  publishers = reporters, slots = deadlines, terms = undefined } = {}) {
  const termsDocument = terms ?? await makeBoardWagerTerms(event, { publicQuote });
  let market;
  for (let value = seed; value < 256; value += 1) {
    try {
      market = await codec.prepare({ ...slots, program: PROOF_MARKET_PROGRAM, publishers, yesWallet, noWallet,
        yesStake: 400_000n, noStake: 500_000n, termsDocument, nonce: new Uint8Array(32).fill(value) });
      break;
    } catch (error) {
      assert.match(error.message, /required PDA bump/);
    }
  }
  const data = new Uint8Array(AURA_PROOF_MARKET_SIZE);
  data.set(market.opening.subarray(0, 48), 0);
  data.set(encoder.encode(yesWallet), 56);
  data.set(encoder.encode(noWallet), 88);
  data.set(market.opening.subarray(48), 120);
  const view = new DataView(data.buffer);
  view.setBigUint64(280, 3n, true);
  if (settled) {
    view.setBigUint64(0, 5n, true);
    view.setBigUint64(48, market.reportBy, true);
  }
  return { pubkey: market.market, account: { owner: PROOF_MARKET_PROGRAM, executable: false,
    data: [Buffer.from(data).toString('base64'), 'base64'], lamports: settled ? 1_442_000 : 2_342_000 }, termsDocument };
}

function fakeRpc({ ordinary = [], publicQuoted = [], pinned = [], genesis = auraDevnetGenesis } = {}) {
  const calls = [];
  const response = value => ({ context: { slot: observedSlot }, value });
  let scans = 0;
  const request = async (method, params) => {
    calls.push({ method, params });
    if (method === 'getGenesisHash') return genesis;
    if (method === 'getAccountInfo') {
      const [key, options] = params;
      assert.equal(options.commitment, 'finalized');
      return response(pinned.find(record => record.pubkey === key)?.account ?? programAccounts.get(key) ?? null);
    }
    assert.equal(method, 'getProgramAccounts');
    const [program, options] = params;
    assert.equal(program, PROOF_MARKET_PROGRAM);
    assert.equal(options.commitment, 'finalized');
    assert.equal(options.withContext, true);
    assert.deepEqual(options.filters.map(filter => filter.dataSize ?? filter.memcmp.offset), [432, 0, 120, 184]);
    const rosterBytes = Buffer.from(options.filters[3].memcmp.bytes, 'base64');
    assert.deepEqual(rosterBytes.subarray(0, 96), Buffer.concat(reporters.map(reporter => encoder.encode(reporter))));
    assert.equal(rosterBytes.readBigUInt64LE(96), 3n);
    if (scans === 1) assert.equal(options.minContextSlot, observedSlot);
    return response(scans++ === 0 ? ordinary : publicQuoted);
  };
  return { calls, request };
}

test('returns none or exactly one authenticated funded market across the canonical terms variants', async () => {
  assert.deepEqual(await discoverAnchorageMarket({ reporters, now, request: fakeRpc().request }),
    { status: 'none', observedSlot });
  const entry = await marketAccount({ publicQuote: true });
  const rpc = fakeRpc({ publicQuoted: [entry] });
  const result = await discoverAnchorageMarket({ reporters, now, request: rpc.request });
  assert.equal(result.status, 'unique');
  assert.equal(result.market, entry.pubkey);
  assert.equal(result.record.status, 'funded');
  assert.equal(result.termsDocument, entry.termsDocument);
  assert.deepEqual(rpc.calls.map(call => call.method), [
    'getGenesisHash', 'getProgramAccounts', 'getProgramAccounts', 'getAccountInfo', 'getAccountInfo',
  ]);
});

test('keeps funded matches ambiguous and an exact address supports finalized settlement resume', async () => {
  const ordinary = await marketAccount();
  const publicQuoted = await marketAccount({ publicQuote: true });
  const scanned = fakeRpc({ ordinary: [ordinary], publicQuoted: [publicQuoted] });
  assert.deepEqual(await discoverAnchorageMarket({ reporters, now, request: scanned.request }), {
    status: 'ambiguous', candidates: [ordinary.pubkey, publicQuoted.pubkey].sort(), observedSlot,
  });
  const past = await marketAccount({ settled: true });
  const pinned = fakeRpc({ pinned: [past] });
  const result = await discoverAnchorageMarket({ reporters, now, market: past.pubkey, request: pinned.request });
  assert.equal(result.status, 'unique');
  assert.equal(result.record.status, 'refunded-no-quorum');
  assert.ok(pinned.calls.every(call => call.method !== 'getProgramAccounts'));
});

test('rejects broken account data, wrong ownership or order, and inexact escrow', async () => {
  const good = await marketAccount();
  const wrongOrder = await marketAccount({ publishers: [reporters[1], reporters[0], reporters[2]] });
  const wrongTerms = await marketAccount({ terms: '{"question":"arbitrary"}' });
  for (const entry of [wrongOrder, wrongTerms, { ...good, account: { ...good.account, owner: namedAddress(6) } },
    { ...good, account: { ...good.account, data: ['not-base64', 'base64'] } },
    { ...good, account: { ...good.account, lamports: 1 } }]) {
    await assert.rejects(discoverAnchorageMarket({ reporters, now, request: fakeRpc({ ordinary: [entry] }).request }));
  }
  const badWindow = await marketAccount({ slots: { ...deadlines, reportBy: deadlines.reportBy + 4_000n } });
  assert.equal((await discoverAnchorageMarket({ reporters, now, request: fakeRpc({ ordinary: [badWindow] }).request })).status, 'none');
});

test('the gate performs no discovery before the event and rejects a foreign genesis before account reads', async () => {
  const rpc = fakeRpc({ genesis: 'foreign' });
  await assert.rejects(discoverAnchorageMarket({ reporters, now: now - 1, request: rpc.request }), /observation window/);
  assert.equal(rpc.calls.length, 0);
  await assert.rejects(discoverAnchorageMarket({ reporters, now, request: rpc.request }), /requires Solana devnet/);
  assert.deepEqual(rpc.calls.map(call => call.method), ['getGenesisHash']);
});
