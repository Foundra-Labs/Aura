import assert from 'node:assert/strict';
import { test } from 'node:test';
import { fileURLToPath } from 'node:url';
import { getBase58Decoder } from '@solana/kit';
import { chromium } from 'playwright';
import { directAssets } from '../pilot/direct-assets.mjs';
import { allowRoute } from './aura-hosted-browser.mjs';
import { withExpiredFundingRetry } from './aura-hosted-funding-retry.mjs';
import { createSubmissionTracker } from './aura-hosted-run.mjs';

const origin = 'https://markets.foundraaura.com';
const desk = `${origin}/markets/`;
const devnet = 'https://api.devnet.solana.com/';
const base58 = getBase58Decoder();
const fixtureId = (byte, length = 32) => base58.decode(new Uint8Array(length).fill(byte));
const yesWallet = fixtureId(1);
const noWallet = fixtureId(2);
const original = {
  market: fixtureId(3), signature: fixtureId(4, 64), blockhash: fixtureId(5),
  expiresAtBlockHeight: 100n, retireAfterBlockHeight: 150n, feeLamports: 10_000n,
};
// An inert byte string stands in for the already authorized wire at the route boundary.
const wire = Buffer.from('Aura offline funding fixture').toString('base64');
const params = [wire, { encoding: 'base64', skipPreflight: false, preflightCommitment: 'confirmed', maxRetries: 2 }];
const staticPaths = ['direct/kit.js', 'direct/direct-chain.js', 'direct/direct-wire.js'];
const assets = new Map(directAssets.filter(([name]) => staticPaths.includes(name)).map(([name, source, contentType]) => [
  `${origin}/${name}`, { contentType, path: fileURLToPath(new URL(`../pilot/${source}`, import.meta.url)) },
]));

test('Chromium loses the funding acknowledgement after one upstream acceptance and the runner recovers the original ID', async t => {
  t.mock.method(globalThis, 'fetch', () => assert.fail('The offline test attempted outbound fetch.'));
  const browser = await chromium.launch({
    executablePath: process.env.AURA_TEST_CHROMIUM,
    args: ['--host-resolver-rules=MAP * ~NOTFOUND'],
  });
  t.after(() => browser.close());
  const context = await browser.newContext({ serviceWorkers: 'block' });
  await context.routeWebSocket('**/*', socket => socket.close());
  const page = await context.newPage();
  const browserRequests = [];
  const upstreamRequests = [];
  const unexpectedRequests = [];
  const sendEvents = [];
  const flow = [];
  const accepted = new Set();
  const pending = { action: 'fund', market: original.market, signature: original.signature, signedWire: wire,
    maySend: true, dropFundingAcknowledgement: true };

  await context.route('**/*', async route => {
    const req = route.request();
    const resource = req.url();
    if (resource === desk && req.method() === 'GET') {
      return route.fulfill({ contentType: 'text/html', body: '<!doctype html><script src="/direct/kit.js"></script>' });
    }
    if (assets.has(resource) && req.method() === 'GET') return route.fulfill(assets.get(resource));
    if (resource === devnet && req.method() === 'OPTIONS') {
      return route.fulfill({ status: 204, headers: {
        'access-control-allow-origin': origin,
        'access-control-allow-methods': 'POST, OPTIONS',
        'access-control-allow-headers': 'content-type',
      } });
    }
    if (resource !== devnet || req.method() !== 'POST') {
      unexpectedRequests.push({ resource, method: req.method() });
      return route.abort();
    }

    const body = req.postDataJSON();
    browserRequests.push(body);
    return allowRoute({
      request: () => req,
      async abort(reason) {
        if (reason === 'connectionreset') {
          assert.equal(sendEvents.at(-1)?.returnedExpectedSignature, true);
          flow.push('browser acknowledgement dropped');
        }
        await route.abort(reason);
      },
      async fetch(options) {
        assert.deepEqual(options, { maxRedirects: 0, maxRetries: 0, timeout: 18_000 });
        assert.deepEqual(body, { jsonrpc: '2.0', id: body.id, method: 'sendTransaction', params });
        upstreamRequests.push(body);
        accepted.add(original.signature);
        flow.push('upstream accepted');
        return { status: () => 200, json: async () => ({ jsonrpc: '2.0', id: body.id, result: original.signature }) };
      },
      fulfill: () => assert.fail('The accepted funding acknowledgement reached browser delivery.'),
    }, page, pending, event => sendEvents.push(event));
  });

  await page.goto(desk);
  await page.evaluate(async () => {
    const { createDevnetRequest } = await import('/direct/direct-chain.js');
    globalThis.sendAuraFixture = createDevnetRequest();
  });
  const sendFromBrowser = () => page.evaluate(input => globalThis.sendAuraFixture('sendTransaction', input), params);
  const statusReads = [];
  const finalizedSlot = 799n;
  const readRpc = {
    getSignatureStatuses(signatures, options) {
      assert.deepEqual(signatures, [original.signature]);
      assert.deepEqual(options, { searchTransactionHistory: true });
      return { async send() {
        assert.equal(accepted.has(original.signature), true);
        const confirmationStatus = statusReads.length === 0 ? 'confirmed' : 'finalized';
        statusReads.push({ signature: signatures[0], confirmationStatus });
        flow.push(`${confirmationStatus} status read`);
        return { value: [{ confirmationStatus, slot: finalizedSlot, err: null }] };
      } };
    },
  };
  let elapsed = 0;
  const journal = [];
  const tracker = createSubmissionTracker({ event: (step, detail) => journal.push({ step, ...detail }) }, {
    readRpc, now: () => elapsed, sleep: async milliseconds => { elapsed += milliseconds; },
  });
  await tracker.onSigned({ ...original, action: 'approve', wallet: yesWallet });
  let browserError;
  const recovered = await withExpiredFundingRetry({
    async attempt(number) {
      assert.equal(number, 1, 'The runner attempted a replacement.');
      return tracker.submit('fund', original.market, noWallet, async () => {
        await tracker.onSigned({ ...original, action: 'fund', wallet: noWallet });
        try {
          return { signature: await sendFromBrowser() };
        } catch (error) {
          browserError = error;
          throw error;
        }
      });
    },
    getExpiredCandidate: error => tracker.getExpiredCandidate(error, original.market, yesWallet, noWallet),
    waitForExpiredFunding: () => assert.fail('Retirement should not run after original finality.'),
    onReplacement: () => assert.fail('Finalized funding should not be replaced.'),
  });

  assert.match(browserError?.message ?? '', /TypeError: Failed to fetch/);
  assert.deepEqual(recovered, { response: undefined, signature: original.signature, slot: finalizedSlot });
  assert.deepEqual(flow, ['upstream accepted', 'browser acknowledgement dropped', 'confirmed status read', 'finalized status read']);
  assert.deepEqual(statusReads, ['confirmed', 'finalized'].map(confirmationStatus => ({ signature: original.signature, confirmationStatus })));
  assert.deepEqual(sendEvents, [
    { action: 'fund', market: original.market, signature: original.signature, status: 'forwarding' },
    { action: 'fund', market: original.market, signature: original.signature, status: 'rpc-response', httpStatus: 200, returnedExpectedSignature: true },
    { action: 'fund', market: original.market, signature: original.signature, status: 'acknowledgement-dropped' },
  ]);
  assert.deepEqual(journal.map(({ step }) => step), ['hosted-signed', 'hosted-signed', 'hosted-response-unknown', 'hosted-finalized']);
  assert.equal(browserRequests.length, 1);
  assert.equal(upstreamRequests.length, 1);

  // An explicit repeat while the original route authorization is still present must be blocked.
  await assert.rejects(sendFromBrowser(), /TypeError: Failed to fetch/);
  assert.equal(browserRequests.length, 2);
  assert.equal(upstreamRequests.length, 1);
  assert.deepEqual(unexpectedRequests, []);
  t.diagnostic('Original path sent once. The forced duplicate reached the route and was blocked before the simulated RPC.');
});
