// Exercise the deployed bundle without a browser global, an archive or a live RPC.
import assert from 'node:assert/strict';
import { readFile } from 'node:fs/promises';
import worker from '../build/direct-site/_worker.js';
import { auraDevnetGenesis } from './aura-published-feed.mjs';

const json = async path => JSON.parse(await readFile(new URL(path, import.meta.url), 'utf8'));
const example = await json('./aura-market-example.json');
const { records } = await json('../fixtures/aura-market-example-devnet.json');
const accounts = new Map(records.filter(r => r.method === 'getAccountInfo').map(r => [r.params[0], r.result]));
const slot = Math.max(...Array.from(accounts.values(), r => Number(r.context.slot.$bigint)));
const original = globalThis.fetch;
try {
  globalThis.fetch = async (_, { body }) => {
    const { id, method, params } = JSON.parse(body);
    let result;
    if (method === 'getGenesisHash') result = auraDevnetGenesis;
    else {
      assert.equal(method, 'getAccountInfo');
      assert.equal(params[1].commitment, 'finalized');
      result = { context: { slot }, value: accounts.get(params[0]).value };
    }
    return Response.json({ jsonrpc: '2.0', id, result });
  };
  const request = new Request('https://aura.test/api/aura-feed?market=' + example.market);
  const response = await worker.fetch(request, {});
  const feed = await response.json();
  assert.equal(response.status, 200, 'Built Worker failed the pinned devnet settlement lookup');
  assert.equal(feed.status, 'fresh');
  assert.equal(feed.markets.length, 1);
  const [record] = feed.markets;
  assert.equal(record.market, example.market);
  assert.equal(record.settlementSlot, example.finalSlot);
  assert.deepEqual(record.payoutLamports, { yes: example.payout.yesAmount, no: example.payout.noAmount });
  console.log('Built Aura Worker verified the recorded settlement without the archive.');
} finally {
  globalThis.fetch = original;
}
