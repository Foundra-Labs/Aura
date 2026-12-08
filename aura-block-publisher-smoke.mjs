import assert from 'node:assert/strict';
import { spawnSync } from 'node:child_process';
import { createHash } from 'node:crypto';
import { closeSync, mkdtempSync, openSync, readFileSync, rmSync, writeFileSync } from 'node:fs';
import { tmpdir } from 'node:os';
import { join } from 'node:path';
import { test } from 'node:test';
import { fileURLToPath } from 'node:url';
import { marketTerms, templates } from './pilot/aura-market-catalog.js';

const executable = fileURLToPath(new URL('./.lake/build/bin/aura-block-publisher', import.meta.url));
const capture = JSON.parse(readFileSync(new URL('./fixtures/aura-market-example-devnet.json', import.meta.url), 'utf8'));
const cutoff = 530292566;
const sha256 = value => createHash('sha256').update(value, 'utf8').digest('hex');
const captures = () => ({ ...structuredClone(capture), records: [
  { method: 'getGenesisHash', params: [], result: 'EtWTRABZaYq6iMfeYKouRu166VU2xqa1wcaWoxPkrZBG' },
  ...structuredClone(capture.records),
] });

function setup(t) {
  const directory = mkdtempSync(join(tmpdir(), 'aura-block-publisher-test-'));
  t.after(() => rmSync(directory, { recursive: true, force: true }));
  const termsPath = join(directory, 'terms.json');
  const fixturePath = join(directory, 'fixture.json');
  return (threshold, fixture = captures(), inputMode = 'stdin') => {
    const terms = marketTerms(templates[0], '', String(threshold));
    writeFileSync(termsPath, terms);
    writeFileSync(fixturePath, JSON.stringify(fixture));
    const input = inputMode === 'file' ? 'ignore' : openSync(fixturePath, 'r');
    try {
      const result = spawnSync(executable, [termsPath, String(cutoff), '--fixture', inputMode === 'file' ? fixturePath : '-'],
        { stdio: [input, 'pipe', 'pipe'], encoding: 'utf8', timeout: 5000 });
      assert.ifError(result.error);
      return { ...result, terms };
    } finally {
      if (typeof input === 'number') closeSync(input);
    }
  };
}

test('independent publishers reproduce browser-native Yes and No evidence from the pinned RPC block', t => {
  const run = setup(t);
  const block = capture.records.find(record => record.method === 'getBlock').result;
  for (const [threshold, verdict, digest] of [
    [1, 'yes', '8d9e34af62cdbedffdd329130359c492a3812b89a95e2251172337a83f67d65c'],
    [16, 'no', 'e657a397f363a813fab14c227b21be573e17d8495341d0652003f38876466a91'],
  ]) {
    const expected = JSON.stringify({
      format: 'foundra-aura/first-devnet-block/v1', cutoff, slot: cutoff, parentSlot: block.parentSlot,
      blockhash: block.blockhash, signaturesSha256: sha256(JSON.stringify(block.signatures)), count: block.signatures.length,
      minimumTransactions: threshold, verdict,
    });
    assert.equal(sha256(expected), digest);
    const inputs = [run(threshold), run(threshold, captures(), 'file')];
    for (const input of inputs) {
      assert.equal(input.status, 0, input.stderr);
      assert.deepEqual(JSON.parse(input.stdout), {
        document: expected, evidenceSha256: digest, termsSha256: sha256(input.terms), slot: cutoff, count: 15, verdict,
      });
    }
    assert.equal(inputs[0].stdout, inputs[1].stdout);
  }
});

test('the publisher fails closed on invalid RPC window, duplicates, or genesis', t => {
  const run = setup(t);
  for (const [method, rewrite, error] of [
    ['getGenesisHash', () => 'mainnet', /devnet RPC/],
    ['getSlot', () => cutoff + 62, /finalize/],
    ['getBlocks', slots => [slots[0], slots[0]], /block list/],
    ['getBlock', block => ({ ...block, parentSlot: cutoff }), /parent before cutoff/],
    ['getBlock', block => ({ ...block, signatures: [...block.signatures, block.signatures[0]] }), /first signatures/],
    ['getBlock', block => ({ ...block, signatures: ['0'.repeat(88)] }), /first signatures/],
  ]) {
    const fixture = captures();
    const record = fixture.records.find(value => value.method === method);
    record.result = rewrite(record.result);
    const result = run(1, fixture);
    assert.equal(result.status, 1);
    assert.equal(result.stdout, '');
    assert.match(result.stderr, error);
  }
});

test('curl receives the endpoint through a private input and errors omit its credentials', t => {
  const directory = mkdtempSync(join(tmpdir(), 'aura-block-publisher-curl-'));
  t.after(() => rmSync(directory, { recursive: true, force: true }));
  const token = 'synthetic-rpc-key-for-redaction-test';
  const termsPath = join(directory, 'terms.json');
  writeFileSync(termsPath, marketTerms(templates[0], '', '1'));
  writeFileSync(join(directory, 'curl'), `#!/bin/sh
printf '%s\\n' "$@" > "$AURA_PUBLISHER_PROBE/argv"
printf '%s' "$AURA_PUBLISHER_RPC" > "$AURA_PUBLISHER_PROBE/inherited-url"
cat > "$AURA_PUBLISHER_PROBE/config"
cat "$AURA_PUBLISHER_PROBE/config" >&2
exit 23
`, { mode: 0o700 });
  const result = spawnSync(executable, [termsPath, String(cutoff)], { encoding: 'utf8', timeout: 5000,
    stdio: ['ignore', 'pipe', 'pipe'],
    env: { ...process.env, PATH: `${directory}:${process.env.PATH}`, AURA_PUBLISHER_PROBE: directory,
      AURA_PUBLISHER_RPC: `https://devnet.example.invalid/rpc?api-key=${token}` } });
  assert.ifError(result.error);
  assert.equal(result.status, 1);
  assert.equal(result.stdout, '');
  assert.match(result.stderr, /getGenesisHash request failed/);
  assert.ok(!result.stderr.includes(token));
  assert.ok(!readFileSync(join(directory, 'argv'), 'utf8').includes(token));
  assert.equal(readFileSync(join(directory, 'inherited-url'), 'utf8'), '');
  assert.ok(readFileSync(join(directory, 'config'), 'utf8').includes(token));
});
