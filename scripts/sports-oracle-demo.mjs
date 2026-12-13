import assert from 'node:assert/strict'
import { spawnSync } from 'node:child_process'
import { mkdtemp, readFile, rm, writeFile } from 'node:fs/promises'
import { tmpdir } from 'node:os'
import { join, resolve } from 'node:path'
import { fileURLToPath, pathToFileURL } from 'node:url'
import { sha256 } from '../pilot/aura-sports-receipt.mjs'

// Release pins, separate from the untrusted receipt bytes. This fixture was
// created with a disposable demo key; it makes no claim about an actual game.
export const DEMO_CONTRACT_SHA256 = '0c2f42e9727b09c58f9b632872a0145e85dc1c500ad1af91b5b48ab1288c909d'
export const DEMO_FINAL_RECEIPT_SHA256 = 'f032ba1bf7d903e2d0d403da2cabfc30ed7e951d0b043d366a210b7f4d15e60d'

const fixtureDir = new URL('../fixtures/sports-oracle-demo/', import.meta.url)
const verifierPath = fileURLToPath(new URL('../pilot/aura-sports-receipt.mjs', import.meta.url))
const expectedVerdicts = [
  ['final', 'yes'],
  ['tampered-winner', null],
  ['wrong-signer', null],
  ['in-progress', 'pending'],
  ['other-event', 'unresolved']
]

// Deliberately minimal comparison: trust the published final status and
// winner. This hypothetical rule has no signature or event checks.
export function winnerOnly(selection, observation) {
  if (observation.status !== 'final' || observation.winner === '') return 'pending'
  return observation.winner === selection ? 'yes' : 'no'
}

export function changedWinnerBytes(finalReceiptBytes) {
  const receipt = JSON.parse(finalReceiptBytes)
  receipt.observation.winner = 'ridge'
  return Buffer.from(JSON.stringify(receipt, null, 2) + '\n')
}

export function compareInvalidEvidence(cases) {
  const invalidCases = cases.filter(row => ['tampered-winner', 'wrong-signer', 'other-event'].includes(row.id))
  const reachesConclusion = value => value === 'yes' || value === 'no'
  return {
    invalidEvidenceCases: invalidCases.length,
    baselineConclusionsOnInvalidEvidence: invalidCases.filter(row => reachesConclusion(row.winnerOnly)).length,
    verifiedConclusionsOnInvalidEvidence: invalidCases.filter(row => reachesConclusion(row.leanVerdict)).length
  }
}

function checkedVerdict(contractPath, receiptPath, expected, id) {
  const run = spawnSync(process.execPath, [verifierPath, DEMO_CONTRACT_SHA256, contractPath, receiptPath], {
    encoding: 'utf8', timeout: 75_000, maxBuffer: 65_536
  })
  if (run.error) throw run.error
  if (expected === null) {
    // Errors reading the input or executing Lean never count as evidence that
    // the signature check rejected the receipt.
    assert.equal(run.status, 1, id)
    assert.equal(run.stdout, '', id)
    assert.equal(run.stderr.trim(), 'Sports receipt: Result signature rejected', id + ': ' + run.stderr)
    return null
  }
  assert.equal(run.status, 0, id + ': ' + run.stderr)
  const actual = run.stdout.trim()
  assert.equal(actual, expected, id)
  return actual
}

export async function replaySportsDemo() {
  const contract = await readFile(new URL('contract.json', fixtureDir))
  const final = await readFile(new URL('final.json', fixtureDir))
  assert.equal(sha256(contract), DEMO_CONTRACT_SHA256, 'Contract release pin')
  assert.equal(sha256(final), DEMO_FINAL_RECEIPT_SHA256, 'Final receipt release pin')
  const { selection } = JSON.parse(contract).terms
  const temp = await mkdtemp(join(tmpdir(), 'aura-demo-'))
  try {
    const contractPath = join(temp, 'contract.json')
    await writeFile(contractPath, contract)
    const cases = []
    for (const [id, expected] of expectedVerdicts) {
      const receipt = id === 'tampered-winner' ? changedWinnerBytes(final) :
        id === 'final' ? final : await readFile(new URL(id + '.json', fixtureDir))
      // Freeze the very bytes used in the hash, baseline, and verifier.
      const receiptPath = join(temp, id + '.json')
      await writeFile(receiptPath, receipt)
      const leanVerdict = checkedVerdict(contractPath, receiptPath, expected, id)
      cases.push({
        id, receiptSha256: sha256(receipt),
        signature: leanVerdict === null ? 'rejected' : 'verified',
        leanVerdict,
        winnerOnly: winnerOnly(selection, JSON.parse(receipt).observation)
      })
    }
    return {
      schema: 'foundra-aura/sports-demo-replay/v1', contractSha256: DEMO_CONTRACT_SHA256,
      cases, comparison: compareInvalidEvidence(cases)
    }
  } finally {
    await rm(temp, { recursive: true, force: true })
  }
}

if (process.argv[1] && pathToFileURL(resolve(process.argv[1])).href === import.meta.url) {
  try {
    const report = await replaySportsDemo()
    process.stdout.write(JSON.stringify(report, null, 2) + '\n')
  } catch (error) {
    process.stderr.write('Sports demo replay failed: ' + error.message + '\n')
    process.exitCode = 1
  }
}
