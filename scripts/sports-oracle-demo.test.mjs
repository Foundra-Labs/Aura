import assert from 'node:assert/strict'
import { readFile } from 'node:fs/promises'
import test from 'node:test'
import { sha256, verifiedLeanInput } from '../pilot/aura-sports-receipt.mjs'
import {
  DEMO_CONTRACT_SHA256, DEMO_FINAL_RECEIPT_SHA256, changedWinnerBytes, compareInvalidEvidence, winnerOnly
} from './sports-oracle-demo.mjs'

const fixture = name => readFile(new URL('../fixtures/sports-oracle-demo/' + name + '.json', import.meta.url))

test('release evidence bytes bind the contract and final receipt to the published hashes', async () => {
  const contract = await fixture('contract')
  const final = await fixture('final')
  assert.equal(sha256(contract), DEMO_CONTRACT_SHA256)
  assert.equal(sha256(final), DEMO_FINAL_RECEIPT_SHA256)
  const input = verifiedLeanInput(DEMO_CONTRACT_SHA256, contract, final)
  assert.equal(input.terms.sourceId, 'foundra:demo-publisher')
  assert.equal(input.terms.selection, input.observation.winner)
  const changed = changedWinnerBytes(final)
  assert.equal(JSON.parse(changed).signature, JSON.parse(final).signature)
  assert.throws(() => verifiedLeanInput(DEMO_CONTRACT_SHA256, contract, changed), /Result signature rejected/)
  const wrongSigner = await fixture('wrong-signer')
  assert.deepEqual(JSON.parse(wrongSigner).observation, input.observation)
  assert.throws(() => verifiedLeanInput(DEMO_CONTRACT_SHA256, contract, wrongSigner), /Result signature rejected/)
  const otherEvent = verifiedLeanInput(DEMO_CONTRACT_SHA256, contract, await fixture('other-event'))
  assert.notEqual(otherEvent.terms.eventId, otherEvent.observation.eventId)
  const ongoing = verifiedLeanInput(DEMO_CONTRACT_SHA256, contract, await fixture('in-progress'))
  assert.equal(ongoing.observation.status, 'inProgress')
})

test('comparison rows use the winner in the evidence and count only the invalid inputs', async () => {
  const selected = JSON.parse(await fixture('contract')).terms.selection
  const final = JSON.parse(await fixture('final')).observation
  assert.equal(winnerOnly(selected, final), 'yes')
  assert.equal(winnerOnly(selected, { ...final, winner: 'ridge' }), 'no')
  assert.equal(winnerOnly(selected, { ...final, status: 'inProgress' }), 'pending')
  const rows = [
    { id: 'final', winnerOnly: 'yes', leanVerdict: 'yes' },
    { id: 'tampered-winner', winnerOnly: 'no', leanVerdict: null },
    { id: 'wrong-signer', winnerOnly: 'yes', leanVerdict: null },
    { id: 'other-event', winnerOnly: 'yes', leanVerdict: 'unresolved' },
    { id: 'in-progress', winnerOnly: 'pending', leanVerdict: 'pending' }
  ]
  assert.deepEqual(compareInvalidEvidence(rows), {
    invalidEvidenceCases: 3, baselineConclusionsOnInvalidEvidence: 3, verifiedConclusionsOnInvalidEvidence: 0
  })
  rows[1].leanVerdict = 'yes'
  assert.equal(compareInvalidEvidence(rows).verifiedConclusionsOnInvalidEvidence, 1)
})
