import { DurableObject } from 'cloudflare:workers';
import * as sdk from '@solana/kit';
import { readUpcomingBytes } from './aura-upcoming-evidence.mjs';
import { createMarketChain } from './aura-market-chain.js';
import { PROOF_MARKET_BINARY_SHA256, PROOF_MARKET_PROGRAM } from './aura-market-deployment.js';
import { DEVNET_GENESIS } from './direct-chain.js';
import { discoverAnchorageMarket } from './aura-anchorage-discovery.mjs';
import { anchorageEnd, anchorageEventId, anchorageReporters, anchorageStart, runAnchorageSettlement } from './aura-anchorage-runner.mjs';

// Workerd provides secure Web Crypto but no browser secure-context flag. This
// module is a private Worker entrypoint, and is never loaded by the wager UI.
if (typeof globalThis.isSecureContext === 'undefined' && crypto.subtle) {
  Object.defineProperty(globalThis, 'isSecureContext', { value: true });
}

const devnetEndpoints = ['https://api.devnet.solana.com/', 'https://explorer-api.devnet.solana.com/',
  'https://solana-devnet.api.onfinality.io/public'];
const readMethods = new Set(['getGenesisHash', 'getProgramAccounts', 'getAccountInfo', 'getSlot', 'getBlockHeight',
  'getSignatureStatuses', 'getSignaturesForAddress', 'getTransaction', 'getLatestBlockhash', 'getFeeForMessage', 'getBalance']);
const requiredMethods = new Set([...readMethods, 'sendTransaction']);
const computeLimit = 2 * 1024 * 1024;
const wrappingLabel = new TextEncoder().encode('Foundra Aura Devnet Reporter Wallets v1');

function checked(condition, message) {
  if (!condition) throw new Error(message);
}

function decodeSecret(value, maxLength) {
  checked(typeof value === 'string' && value.length <= maxLength && /^[A-Za-z0-9+/]+={0,2}$/.test(value), 'Custody binding is unavailable');
  return Uint8Array.from(atob(value), byte => byte.charCodeAt(0));
}

async function loadSigners({ AURA_DEVNET_ENVELOPE_KEY, AURA_DEVNET_SEALED_REPORTERS }) {
  const ciphertext = decodeSecret(AURA_DEVNET_SEALED_REPORTERS, 512);
  const wrapper = decodeSecret(AURA_DEVNET_ENVELOPE_KEY, 2048);
  let key;
  try {
    key = await crypto.subtle.importKey('pkcs8', wrapper, { name: 'RSA-OAEP', hash: 'SHA-256' }, false, ['decrypt']);
  } finally {
    wrapper.fill(0);
  }
  const bytes = new Uint8Array(await crypto.subtle.decrypt({ name: 'RSA-OAEP', label: wrappingLabel }, key, ciphertext));
  try {
    checked(bytes.length === 96, 'Custody envelope has unexpected length');
    const signers = await Promise.all(anchorageReporters.map((_, i) =>
      sdk.createKeyPairSignerFromPrivateKeyBytes(bytes.subarray(i * 32, (i + 1) * 32))));
    checked(signers.every((signer, i) => signer.address === anchorageReporters[i]), 'Custody does not match the Anchorage roster');
    return signers;
  } finally {
    bytes.fill(0);
  }
}

function createRequest(heliusApiKey) {
  let id = 0;
  let preferred;
  let nextRequest = 0;
  const verified = new Set();
  const endpoints = typeof heliusApiKey === 'string' && heliusApiKey.trim()
    ? ['https://devnet.helius-rpc.com/?' + new URLSearchParams({ 'api-key': heliusApiKey.trim() }), ...devnetEndpoints]
    : devnetEndpoints;
  async function rpc(endpoint, method, params) {
    const waitUntil = Math.max(Date.now(), nextRequest);
    nextRequest = waitUntil + 450;
    if (waitUntil > Date.now()) await new Promise(resolve => setTimeout(resolve, waitUntil - Date.now()));
    const requestId = ++id;
    const response = await fetch(endpoint, { method: 'POST', redirect: 'manual', signal: AbortSignal.timeout(7_000),
      headers: { 'Content-Type': 'application/json' },
      body: JSON.stringify({ jsonrpc: '2.0', id: requestId, method, params }) });
    checked(response.ok, 'Devnet RPC HTTP ' + response.status);
    const result = JSON.parse(new TextDecoder().decode(await readUpcomingBytes(response, computeLimit)));
    checked(result.id === requestId && Object.hasOwn(result, 'result'), 'Devnet rejected ' + method);
    return result.result;
  }
  return async (method, params = []) => {
    checked(requiredMethods.has(method), 'Unexpected devnet method');
    let failure;
    for (const endpoint of preferred ? [preferred, ...endpoints.filter(other => other !== preferred)] : endpoints) {
      if (!verified.has(endpoint)) {
        try {
          checked(await rpc(endpoint, 'getGenesisHash', []) === DEVNET_GENESIS, 'Unexpected cluster');
          verified.add(endpoint);
        } catch (error) {
          failure = error;
          continue;
        }
      }
      if (method === 'getGenesisHash') {
        preferred = endpoint;
        return DEVNET_GENESIS;
      }
      if (method === 'sendTransaction') return rpc(endpoint, method, params);
      try {
        const value = await rpc(endpoint, method, params);
        preferred = endpoint;
        return value;
      } catch (error) {
        failure = error;
      }
    }
    throw failure;
  };
}

function journalFrom(sql) {
  return {
    async read() {
      const prior = sql.exec('SELECT detail FROM progress WHERE id = 1').toArray()[0];
      return prior ? JSON.parse(prior.detail) : undefined;
    },
    async save(value) {
      sql.exec('INSERT OR REPLACE INTO progress (id, detail) VALUES (1, ?)', JSON.stringify(value));
    },
    async archive() {
      const record = sql.exec('SELECT bytes FROM archive WHERE id = 1').toArray()[0];
      return record ? new Uint8Array(record.bytes) : null;
    },
    async saveArchive(bytes) {
      sql.exec('INSERT OR IGNORE INTO archive (id, bytes) VALUES (1, ?)', Uint8Array.from(bytes).buffer);
    },
  };
}

export class AnchorageSettlement extends DurableObject {
  constructor(ctx, env) {
    super(ctx, env);
    const sql = ctx.storage.sql;
    sql.exec('CREATE TABLE IF NOT EXISTS progress (id INTEGER PRIMARY KEY, detail TEXT NOT NULL)');
    sql.exec('CREATE TABLE IF NOT EXISTS archive (id INTEGER PRIMARY KEY, bytes BLOB NOT NULL)');
    sql.exec('CREATE TABLE IF NOT EXISTS readiness (id INTEGER PRIMARY KEY)');
    this.journal = journalFrom(sql);
    this.running = undefined;
  }

  async step() {
    if (this.running) return this.running;
    this.running = this.run().finally(() => { this.running = undefined; });
    return this.running;
  }

  async run() {
    const now = Date.now();
    if (now >= anchorageEnd) return { status: 'automation-ended' };
    const request = createRequest(this.env.AURA_HELIUS_API_KEY);
    const sql = this.ctx.storage.sql;
    if (!sql.exec('SELECT id FROM readiness WHERE id = 1').toArray().length) {
      await loadSigners(this.env);
      checked(await request('getGenesisHash') === DEVNET_GENESIS, 'Unexpected readiness cluster');
      const markets = await discoverAnchorageMarket({ request, reporters: anchorageReporters, now: Math.max(now, anchorageStart) });
      sql.exec('INSERT INTO readiness (id) VALUES (1)');
      console.log(JSON.stringify({ event: anchorageEventId, status: 'custody-ready', network: 'solana:devnet', reporters: 3,
        marketScan: markets.status, finalizedSlot: markets.observedSlot }));
    }
    const chain = createMarketChain(PROOF_MARKET_PROGRAM, (method, params) => {
      if (method !== 'sendTransaction') return request(method, params);
      const wire = Uint8Array.from(atob(params[0]), byte => byte.charCodeAt(0));
      return sdk.getSignatureFromTransaction(sdk.getTransactionDecoder().decode(wire));
    }, PROOF_MARKET_BINARY_SHA256, { sdk, now: () => now });
    return runAnchorageSettlement({ now, journal: this.journal, discover: discoverAnchorageMarket,
      chain: { ...chain, mode: 'prepare-only' }, request, sdk, loadSigners: () => loadSigners(this.env) });
  }
}

export default {
  fetch() { return new Response(null, { status: 404 }); },
  async scheduled(_trigger, env) {
    const job = env.AURA_ANCHORAGE_RUN.getByName(anchorageEventId);
    const result = await job.step();
    if (result.status !== 'awaiting-observation') console.log(JSON.stringify({ event: anchorageEventId, ...result }));
  },
};
