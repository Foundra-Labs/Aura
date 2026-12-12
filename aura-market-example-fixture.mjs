import assert from 'node:assert/strict';
import { createHash } from 'node:crypto';
import { readFile, writeFile } from 'node:fs/promises';
import { connectDevnet } from './forecast-proof.mjs';
import { connectBlockRpc } from './range-block-observation.mjs';

const FORMAT = 'foundra-aura/devnet-rpc-fixture/v1';
const RPC_URL = 'https://api.devnet.solana.com';
const FIXTURE = new URL('./fixtures/aura-market-example-devnet.json', import.meta.url);
const FIXTURE_SHA256 = '9970c9f5b254a1cd629f6107e5c7af4297d66ce61e5b99f27cb3f859b5b25f82';
const SOURCE_METHODS = new Set(['getSlot', 'getBlocks', 'getBlock']);

const sha256 = bytes => createHash('sha256').update(bytes).digest('hex');

// Solana Kit exposes some u64 response values as BigInt. Preserve their type and
// exact value without changing the number fields returned by the block reader.
const preserveBigInt = (_, value) => typeof value === 'bigint' ? { $bigint: value.toString() } : value;

function restoreBigInt(_, value) {
  if (value && typeof value === 'object' && Object.keys(value).length === 1 && Object.hasOwn(value, '$bigint')) {
    assert.match(value.$bigint, /^-?(0|[1-9][0-9]{0,19})$/, 'Invalid fixture integer.');
    return BigInt(value.$bigint);
  }
  return value;
}

const keyFor = (method, params) => JSON.stringify([method, params], preserveBigInt);

function boundedInputs(read) {
  const request = method => (...params) => ({ send: options => read(method, params, options) });
  return {
    rpc: { getAccountInfo: request('getAccountInfo'), getTransaction: request('getTransaction') },
    connectSource: async () => (method, params) => {
      assert.ok(SOURCE_METHODS.has(method), 'Unsupported fixture source method.');
      return read(method, params);
    },
  };
}

export async function recordMarketExampleFixture() {
  const rpc = await connectDevnet({ paceRequests: true });
  const records = new Map();
  let source;
  async function readSource(method, params) {
    source ??= connectBlockRpc(RPC_URL);
    return (await source)(method, params);
  }
  return {
    ...boundedInputs(async (method, params, options) => {
      const key = keyFor(method, params);
      assert.ok(!records.has(key), 'Repeated fixture request.');
      const result = SOURCE_METHODS.has(method)
        ? await readSource(method, params)
        : await rpc[method](...params).send(options);
      records.set(key, { method, params, result });
      return result;
    }),
    async save(path) {
      const fixture = {
        format: FORMAT,
        network: 'solana:devnet',
        rpc: RPC_URL,
        observedAt: new Date().toISOString(),
        records: [...records.keys()].sort().map(key => records.get(key)),
      };
      const bytes = JSON.stringify(fixture, preserveBigInt, 2) + '\n';
      await writeFile(path, bytes, { flag: 'wx', mode: 0o600 });
      return sha256(bytes);
    },
  };
}

export async function readMarketExampleFixture(path = FIXTURE) {
  const bytes = await readFile(path);
  assert.equal(sha256(bytes), FIXTURE_SHA256, 'Devnet fixture SHA-256 differs from the release pin.');
  const fixture = JSON.parse(bytes, restoreBigInt);
  assert.equal(fixture.format, FORMAT);
  assert.equal(fixture.network, 'solana:devnet');
  assert.equal(fixture.rpc, RPC_URL);
  const records = new Map();
  const accountSlots = new Map();
  for (const { method, params, result } of fixture.records) {
    const key = keyFor(method, params);
    assert.ok(!records.has(key), 'Repeated fixture record.');
    records.set(key, result);
    if (method === 'getAccountInfo' && params[1]?.commitment === 'finalized') {
      accountSlots.set(params[0], result.context.slot);
    }
  }
  return {
    ...boundedInputs(async (method, params) => {
      const key = keyFor(method, params);
      assert.ok(records.has(key), 'Required RPC response absent from the fixture.');
      const result = records.get(key);
      records.delete(key);
      return result;
    }),
    observedAt: fixture.observedAt,
    finalizedAccountSlot: address => accountSlots.get(address),
    verifyConsumed: () => assert.equal(records.size, 0, 'Fixture contains unused RPC responses.'),
  };
}
