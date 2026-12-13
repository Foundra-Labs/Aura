import assert from 'node:assert/strict';
import { readFile, writeFile } from 'node:fs/promises';
import { rangeObservationId, rangeObservationPayload, SHARE_FORMAT } from './range-observation.mjs';

export const BLOCK_FEED = 'solana-devnet:first-finalized-block-transaction-count:v1';
export const BLOCK_UNIT = 'transactions';
export const OBSERVATION_WINDOW_SLOTS = 64n;
const BLOCKS_COMMITMENT = 'finalized';
const DEVNET_GENESIS = 'EtWTRABZaYq6iMfeYKouRu166VU2xqa1wcaWoxPkrZBG';
const DEVNET_RPC = 'https://api.devnet.solana.com';
const ADDRESS = /^[1-9A-HJ-NP-Za-km-z]{32,44}$/;
const SIGNATURE = /^[1-9A-HJ-NP-Za-km-z]{64,88}$/;

function slotNumber(slot) {
  const value = Number(slot);
  assert.ok(Number.isSafeInteger(value) && value > 0, 'Expected a positive Solana slot in the JSON integer range.');
  return value;
}

// The point interval uses one first signature per transaction, including votes and failures.
export async function measureBlockObservation(rpc, cutoff) {
  const start = slotNumber(cutoff);
  const end = slotNumber(BigInt(start) + OBSERVATION_WINDOW_SLOTS - 1n);
  const finalized = await rpc('getSlot', [{ commitment: BLOCKS_COMMITMENT }]);
  assert.ok(Number.isSafeInteger(finalized) && finalized >= end,
    'The observation window is still finalizing. Read again once finalized slot ' + end + ' is reached.');
  const slots = await rpc('getBlocks', [start, end, { commitment: BLOCKS_COMMITMENT, minContextSlot: end }]);
  assert.ok(Array.isArray(slots) && slots.length > 0, 'No finalized block is available for the committed window.');
  assert.ok(slots.every((slot, index) => Number.isSafeInteger(slot) && slot >= start && slot <= end &&
    (index === 0 || slot > slots[index - 1])), 'The RPC returned an invalid block list.');
  const first = slots[0];
  const block = await rpc('getBlock', [first, { commitment: BLOCKS_COMMITMENT, encoding: 'json',
    transactionDetails: 'signatures', rewards: false, maxSupportedTransactionVersion: 0 }]);
  assert.ok(block && Number.isSafeInteger(block.parentSlot) && block.parentSlot >= 0 && block.parentSlot < start,
    'The first returned block does not link to a parent before the window.');
  assert.ok(Array.isArray(block.signatures) && block.signatures.every(value =>
    typeof value === 'string' && SIGNATURE.test(value)) &&
    new Set(block.signatures).size === block.signatures.length, 'The RPC did not return one valid first signature per transaction.');
  assert.match(block.blockhash, ADDRESS, 'Missing or invalid finalized block hash.');
  const count = BigInt(block.signatures.length);
  const observationId = rangeObservationId(BLOCK_FEED, BLOCK_UNIT, start);
  return {
    cluster: 'devnet', feed: BLOCK_FEED, unit: BLOCK_UNIT, cutoff: String(start), windowEnd: String(end),
    blockSlot: String(first), parentSlot: String(block.parentSlot), blockhash: block.blockhash,
    observationId: observationId.toString('hex'), bounds: [String(count), String(count)],
    payloadHex: rangeObservationPayload(observationId, count, count).toString('hex'),
  };
}

export function blockSourceShare(observation, publisher, receipt, transaction) {
  assert.match(publisher, ADDRESS, 'Expected a publisher address.');
  assert.match(receipt, ADDRESS, 'Expected a receipt address.');
  assert.notEqual(publisher, receipt, 'Use separate publisher and receipt keys.');
  assert.match(transaction, SIGNATURE, 'Expected the publication transaction signature.');
  assert.equal(observation.cluster, 'devnet');
  assert.equal(observation.feed, BLOCK_FEED);
  assert.equal(observation.unit, BLOCK_UNIT);
  assert.match(observation.cutoff, /^[1-9][0-9]*$/);
  const observationId = rangeObservationId(BLOCK_FEED, BLOCK_UNIT, slotNumber(observation.cutoff));
  assert.equal(observation.observationId, observationId.toString('hex'));
  const [lower, upper] = observation.bounds;
  assert.match(lower, /^(0|[1-9][0-9]{0,19})$/);
  assert.equal(lower, upper, 'Use the exact counted value for both bounds.');
  assert.equal(observation.payloadHex, rangeObservationPayload(observationId, lower, upper).toString('hex'));
  return { format: SHARE_FORMAT, publisher, receipt, observationId: observation.observationId,
    bounds: [lower, upper], transaction };
}

export async function connectBlockRpc(endpoint = DEVNET_RPC) {
  const url = new URL(endpoint);
  assert.equal(url.protocol, 'https:', 'Use an HTTPS Solana devnet RPC URL.');
  const rpc = async (method, params) => {
    const response = await fetch(url, { method: 'POST', redirect: 'error',
      headers: { 'content-type': 'application/json' }, body: JSON.stringify({ jsonrpc: '2.0', id: 1, method, params }),
      signal: AbortSignal.timeout(12_000) });
    assert.ok(response.ok, method + ' returned HTTP ' + response.status + '.');
    const data = await response.json();
    assert.ok(data && data.id === 1 && Object.hasOwn(data, 'result'), method + ' failed on the configured devnet RPC.');
    return data.result;
  };
  assert.equal(await rpc('getGenesisHash', []), DEVNET_GENESIS, 'Use a Solana devnet RPC endpoint.');
  return rpc;
}

if (import.meta.main) {
  const [first, ...args] = process.argv.slice(2);
  let output;
  if (first === 'share') {
    assert.equal(args.length, 4, 'Use share <observation.json> <publisher-address> <receipt-address> <transaction-signature>.');
    const [file, publisher, receipt, transaction] = args;
    output = blockSourceShare(JSON.parse(await readFile(file, 'utf8')), publisher, receipt, transaction);
  } else {
    assert.ok(typeof first === 'string' && /^[1-9][0-9]*$/.test(first) && args.length <= 1,
      'Use node --use-env-proxy range-block-observation.mjs <cutoff-slot> [new-payload.bin].');
    output = await measureBlockObservation(await connectBlockRpc(process.env.AURA_PILOT_RPC ?? DEVNET_RPC), BigInt(first));
    if (args[0]) await writeFile(args[0], Buffer.from(output.payloadHex, 'hex'), { flag: 'wx', mode: 0o600 });
  }
  console.log(JSON.stringify(output, null, 2));
}
