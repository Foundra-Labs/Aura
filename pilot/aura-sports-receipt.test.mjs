import test from 'node:test'
import assert from 'node:assert/strict'
import { generateKeyPairSync, sign } from 'node:crypto'
import { mkdtemp, rm, writeFile } from 'node:fs/promises'
import { tmpdir } from 'node:os'
import { join } from 'node:path'
import { fileURLToPath } from 'node:url'
import { spawnSync } from 'node:child_process'
import { observationSigningBytes, sha256, verifiedLeanInput } from './aura-sports-receipt.mjs'

const cli = fileURLToPath(new URL('./aura-sports-receipt.mjs', import.meta.url))
const bytes = data => Buffer.from(JSON.stringify(data), 'utf8')

function fixture() {
  const { privateKey, publicKey } = generateKeyPairSync('ed25519')
  const raw = Buffer.from(publicKey.export({ format: 'jwk' }).x, 'base64url')
  const identity = {
    sourceId: 'fixture-source', keyId: sha256(raw), eventId: 'fixture:001',
    edition: 'official-final', revision: 1, participants: ['team-a', 'team-b']
  }
  const terms = { ruleVersion: 'participant-wins-v1', ...identity, selection: 'team-a', notBefore: 10, notAfter: 30 }
  const contract = { schema: 'foundra-aura/sports-contract/v1', publicKey: raw.toString('base64'), terms }
  const observation = { ...identity, publishedAt: 20, status: 'final', winner: 'team-a' }
  function makeReceipt(source = observation, signer = privateKey) {
    const signature = sign(null, observationSigningBytes(source), signer).toString('base64')
    return { schema: 'foundra-aura/sports-receipt/v1', observation: source, signature }
  }
  const contractBytes = bytes(contract)
  const digest = sha256(contractBytes)
  const read = receipt => verifiedLeanInput(digest, contractBytes, bytes(receipt))
  return { contract, contractBytes, digest, observation, makeReceipt, read, terms, privateKey }
}

test('source signature covers a versioned, fixed-order event statement', () => {
  const f = fixture()
  const v = f.observation
  const independentlyEncoded = 'foundra-aura/sports-source-observation/v1\n' +
    JSON.stringify([v.sourceId, v.keyId, v.eventId, v.edition, 1, ['team-a', 'team-b'], 20, 'final', 'team-a'])
  assert.equal(observationSigningBytes(v).toString('utf8'), independentlyEncoded)
  assert.deepEqual(f.read(f.makeReceipt()), { terms: f.terms, observation: v })
  assert.deepEqual(verifiedLeanInput(f.digest, f.contractBytes), { terms: f.terms, observation: null })
})

test('altering the contract, including its source key or selection, invalidates the committed digest', () => {
  const f = fixture()
  const other = fixture()
  for (const contract of [
    { ...f.contract, publicKey: other.contract.publicKey },
    { ...f.contract, terms: { ...f.terms, selection: 'team-b' } }
  ]) {
    assert.throws(() => verifiedLeanInput(f.digest, bytes(contract), bytes(f.makeReceipt())), /commitment mismatch/)
  }
  const bad = bytes({ ...f.contract, publicKey: other.contract.publicKey })
  assert.throws(() => verifiedLeanInput(sha256(bad), bad), /key fingerprint mismatch/)
})

test('only the key in independently committed terms may sign, even when the result names that key', () => {
  const f = fixture()
  const other = fixture()
  assert.throws(() => f.read(f.makeReceipt(f.observation, other.privateKey)), /signature rejected/)
  assert.throws(() => f.read({ ...f.makeReceipt(), publicKey: other.contract.publicKey }), /Unexpected fields/)
  assert.throws(() => f.read({ ...f.makeReceipt(), signature: 'AA==' }), /Invalid Ed25519 signature/)
  const unsignedDomain = sign(null, bytes(f.observation), f.privateKey).toString('base64')
  assert.throws(() => f.read({ ...f.makeReceipt(), signature: unsignedDomain }), /signature rejected/)
})

test('edits to the outcome, edition, identity, or timing invalidate an existing signature', () => {
  const f = fixture()
  const receipt = f.makeReceipt()
  for (const field of [
    { winner: 'team-b' }, { status: 'draw' }, { eventId: 'fixture:002' }, { sourceId: 'other-source' },
    { edition: 'provisional' }, { revision: 2 }, { participants: ['team-b', 'team-a'] }, { publishedAt: 24 }
  ]) {
    assert.throws(() => f.read({ ...receipt, observation: { ...receipt.observation, ...field } }), /signature rejected/)
  }
})

test('malformed records, ambiguous JSON, and unsupported result extensions are rejected', () => {
  const f = fixture()
  const receipt = f.makeReceipt()
  for (const suffix of ['"winner":"team-b",', '"w\\u0069nner":"team-b",']) {
    const dup = Buffer.from(JSON.stringify(receipt).replace('"winner":', suffix + '"winner":'))
    assert.throws(() => verifiedLeanInput(f.digest, f.contractBytes, dup), /Duplicate field/)
  }
  assert.throws(() => f.read({ ...receipt, observation: { ...f.observation, overrides: [] } }), /Unexpected fields/)
  assert.throws(() => f.makeReceipt({ ...f.observation, publishedAt: 0.5 }), /Invalid time or status/)
  assert.throws(() => f.makeReceipt({ ...f.observation, participants: ['team-a', 'team-a'] }), /participant roster/)
  const invalidUtf8 = Buffer.concat([Buffer.from('{"key":"'), Buffer.from([0xff]), Buffer.from('"}')])
  assert.throws(() => verifiedLeanInput(sha256(invalidUtf8), invalidUtf8))
})

test('one signed fact may be checked against two separately committed selections', () => {
  const f = fixture()
  const receipt = f.makeReceipt()
  const alternate = bytes({ ...f.contract, terms: { ...f.terms, selection: 'team-b' } })
  const input = verifiedLeanInput(sha256(alternate), alternate, bytes(receipt))
  assert.equal(input.terms.selection, 'team-b')
  assert.deepEqual(input.observation, f.read(receipt).observation)
})

async function withFiles(f, callback) {
  const dir = await mkdtemp(join(tmpdir(), 'aura-sports-receipt-'))
  try {
    const contract = join(dir, 'terms.json')
    const receipt = join(dir, 'receipt.json')
    await writeFile(contract, f.contractBytes)
    async function run(args, result) {
      const paths = [contract]
      if (result !== undefined) {
        await writeFile(receipt, bytes(result))
        paths.push(receipt)
      }
      return spawnSync(process.execPath, [cli, ...args, f.digest, ...paths], { encoding: 'utf8', timeout: 90_000 })
    }
    await callback(run)
  } finally {
    await rm(dir, { recursive: true, force: true })
  }
}

test('CLI emits verified input only after a successful signature check', async () => {
  const f = fixture()
  await withFiles(f, async run => {
    const accepted = await run(['--verified-input'], f.makeReceipt())
    assert.equal(accepted.status, 0, accepted.stderr)
    assert.deepEqual(JSON.parse(accepted.stdout), { terms: f.terms, observation: f.observation })
    const rejected = await run(['--verified-input'], { ...f.makeReceipt(), signature: 'bad' })
    assert.equal(rejected.status, 1)
    assert.equal(rejected.stdout, '')
  })
})

// CI enables this after building the Lean module. The verifier defaults to this
// path; the JSON bridge alone is not an authenticated settlement result.
test('CLI authenticates a source fact and obtains its verdict from the Lean evaluator', {
  skip: process.env.AURA_TEST_SPORTS_LEAN !== '1'
}, async () => {
  const f = fixture()
  await withFiles(f, async run => {
    for (const [change, expected] of [
      [null, 'pending'], [{}, 'yes'], [{ winner: 'team-b' }, 'no'],
      [{ status: 'draw', winner: '' }, 'void'], [{ status: 'postponed', winner: '' }, 'pending'],
      [{ status: 'contested', winner: '' }, 'unresolved'],
      [{ revision: 2 }, 'unresolved'], [{ publishedAt: 31 }, 'unresolved'], [{ eventId: 'fixture:002' }, 'unresolved']
    ]) {
      const signed = change === null ? undefined : f.makeReceipt({ ...f.observation, ...change })
      const result = await run([], signed)
      assert.equal(result.status, 0, result.stderr)
      assert.equal(result.stdout.trim(), expected)
    }
  })
})

