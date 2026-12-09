import { readFile } from 'node:fs/promises';
import * as addresses from '@solana/addresses';
import { verifyAuraProgram } from '../aura-proof-market-codec.mjs';
import { PROOF_MARKET_BINARY_SHA256, PROOF_MARKET_PROGRAM } from '../pilot/aura-market-deployment.js';
import { liveChallengeFeed } from '../pilot/aura-live-challenges.js';
import { auraDevnetGenesis } from '../pilot/aura-published-feed.mjs';
import { directHeaders, directPagePolicy } from '../pilot/direct-assets.mjs';

const origin = 'https://markets.foundraaura.com';
const rpcUrl = 'https://api.devnet.solana.com';
const javascript = /^(?:text|application)\/javascript$/;
const json = /^application\/json$/;

function requireValue(condition, message) {
  if (!condition) throw new Error(message);
}

async function readResponse(fetchImpl, url, options, { label, limit, type }) {
  let response;
  try {
    response = await fetchImpl(url, {
      ...options,
      credentials: 'omit',
      redirect: 'error',
      signal: AbortSignal.timeout(12_000),
    });
  } catch {
    throw new Error(`${label} request failed.`);
  }
  if (response.status !== 200 || !type.test(response.headers.get('content-type')?.split(';')[0].trim().toLowerCase())) {
    await response.body?.cancel().catch(() => {});
    throw new Error(`${label} returned an unexpected status or content type (HTTP ${response.status}).`);
  }

  requireValue(response.body, `${label} returned no body.`);
  const reader = response.body.getReader();
  const decoder = new TextDecoder('utf-8', { fatal: true, ignoreBOM: true });
  const chunks = [];
  let bytes = 0;
  try {
    while (true) {
      const { value, done } = await reader.read();
      if (done) break;
      bytes += value.byteLength;
      if (bytes > limit) {
        await reader.cancel().catch(() => {});
        break;
      }
      chunks.push(decoder.decode(value, { stream: true }));
    }
    chunks.push(decoder.decode());
  } catch {
    await reader.cancel().catch(() => {});
    throw new Error(`${label} response could not be decoded.`);
  } finally {
    reader.releaseLock();
  }
  requireValue(bytes <= limit, `${label} response exceeded its byte limit.`);
  return chunks.join('');
}

function parseJson(text, label) {
  try {
    return JSON.parse(text);
  } catch {
    throw new Error(`${label} returned malformed JSON.`);
  }
}

function isSlot(slot) {
  return Number.isSafeInteger(slot) && slot > 0;
}

async function readChallengeFeed(fetchImpl) {
  try {
    const label = 'Hosted Aura public challenge feed';
    const text = await readResponse(fetchImpl, `${origin}/api/aura-challenges`, {}, { label, limit: 64 * 1024, type: json });
    const feed = parseJson(text, label);
    if (feed?.format === liveChallengeFeed && feed.network === 'solana:devnet' &&
        (feed.status === 'fresh' || feed.status === 'stale') && isSlot(feed.finalizedSlot)) {
      return { status: feed.status, finalizedSlot: feed.finalizedSlot };
    }
  } catch {
    // The feed is observational. The official endpoint supplies the pilot's finalized slot.
  }
  return { status: 'unavailable', finalizedSlot: null };
}

export async function preflightHostedAura({ fetchImpl = globalThis.fetch } = {}) {
  const [desk, app, pins, deskSource, appSource] = await Promise.all([
    readResponse(fetchImpl, `${origin}/markets/`, {}, { label: 'Hosted Aura market desk', limit: 256 * 1024, type: /^text\/html$/ }),
    readResponse(fetchImpl, `${origin}/markets/app.js`, {}, { label: 'Hosted Aura browser app', limit: 512 * 1024, type: javascript }),
    readResponse(fetchImpl, `${origin}/markets/aura-market-deployment.js`, {}, { label: 'Hosted Aura deployment pins', limit: 4 * 1024, type: javascript }),
    readFile(new URL('../pilot/aura-markets.html', import.meta.url), 'utf8'),
    readFile(new URL('../pilot/aura-markets-app.js', import.meta.url), 'utf8'),
  ]);
  requireValue(desk.includes('class="aura-terminal-page"') && desk.includes('id="wallet-button"') &&
    desk.includes('<script type="module" src="/markets/app.js"></script>'), 'Hosted Aura market desk markers are missing.');
  requireValue(/\bfrom\s+['"]\.\/aura-market-deployment\.js['"]\s*;/.test(app), 'Hosted Aura browser app deployment import is missing.');
  const declarations = /^\s*export const PROOF_MARKET_PROGRAM = '([1-9A-HJ-NP-Za-km-z]{32,44})';\s+export const PROOF_MARKET_BINARY_SHA256 = '([a-f0-9]{64})';\s*$/;
  const [, program, binarySha256] = declarations.exec(pins) ?? [];
  requireValue(program === PROOF_MARKET_PROGRAM && binarySha256 === PROOF_MARKET_BINARY_SHA256,
    'Hosted Aura deployment pins differ from the checked-in release.');

  let requestId = 0;
  async function rpc(method, params) {
    const id = ++requestId;
    const label = `Solana devnet ${method}`;
    const text = await readResponse(fetchImpl, rpcUrl, {
      method: 'POST',
      headers: { 'Content-Type': 'application/json' },
      body: JSON.stringify({ jsonrpc: '2.0', id, method, params }),
    }, { label, limit: method === 'getAccountInfo' ? 256 * 1024 : 16 * 1024, type: json });
    const payload = parseJson(text, label);
    requireValue(payload?.jsonrpc === '2.0' && payload.id === id && !Object.hasOwn(payload, 'error') &&
      Object.hasOwn(payload, 'result'), `${label} returned an unexpected RPC response.`);
    return payload.result;
  }

  requireValue(await rpc('getGenesisHash', []) === auraDevnetGenesis, 'Solana RPC genesis hash differs from Solana devnet.');
  const finalizedSlot = await rpc('getSlot', [{ commitment: 'finalized' }]);
  requireValue(isSlot(finalizedSlot), 'Solana devnet returned an invalid finalized slot.');
  try {
    await verifyAuraProgram(addresses, program, async address => {
      const response = await rpc('getAccountInfo', [address, { commitment: 'finalized', encoding: 'base64', minContextSlot: finalizedSlot }]);
      requireValue(Number.isSafeInteger(response?.context?.slot) && response.context.slot >= finalizedSlot &&
        (response.value === null || (response.value?.data?.[1] === 'base64' && typeof response.value.data[0] === 'string')),
      'Solana devnet returned an invalid finalized account response.');
      return response.value;
    }, binarySha256);
  } catch (error) {
    if (error instanceof DOMException) throw new Error('Solana devnet account data could not be decoded.');
    throw error;
  }

  const builtDesk = deskSource.replace('<meta charset="utf-8">', '<meta charset="utf-8">\n' +
    '  <meta http-equiv="Content-Security-Policy" content="' + directPagePolicy + '">\n' +
    '  <meta name="referrer" content="' + directHeaders['Referrer-Policy'] + '">');
  return {
    origin, rpcUrl, program, binarySha256, finalizedSlot,
    deskMatchesSource: desk === builtDesk,
    appMatchesSource: app === appSource,
    hostedChallengeFeed: await readChallengeFeed(fetchImpl),
  };
}

if (import.meta.main) {
  try {
    console.log(JSON.stringify(await preflightHostedAura()));
  } catch (error) {
    console.error(`Aura hosted preflight failed. ${error.message}`);
    process.exitCode = 1;
  }
}
