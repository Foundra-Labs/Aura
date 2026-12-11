const contractPin = '0c2f42e9727b09c58f9b632872a0145e85dc1c500ad1af91b5b48ab1288c909d'
const finalPin = 'f032ba1bf7d903e2d0d403da2cabfc30ed7e951d0b043d366a210b7f4d15e60d'
const reportPins = /* compiled-report-pins */ null;
const descriptions = {
  final: 'The demo publisher signed a final result declaring Harbor the winner.',
  'tampered-winner': 'Your browser changes the winner from Harbor to Ridge and keeps the original signature.',
  'wrong-signer': 'Another key signed the result. The contract still names the original publisher.',
  'in-progress': 'The publisher signed an update while the game was still in progress.',
  'other-event': 'The publisher signed a final result for another Harbor–Ridge game.'
}
const fixtureDecisions = { final: 'yes', 'tampered-winner': null, 'wrong-signer': null, 'in-progress': 'pending', 'other-event': 'unresolved' }
const resultFields = ['sourceId', 'keyId', 'eventId', 'edition', 'revision', 'participants', 'publishedAt', 'status', 'winner']
const encoder = new TextEncoder()
const decoder = new TextDecoder('utf-8', { fatal: true })
const byId = id => document.getElementById(id)
const choice = byId('case-choice')
const submit = byId('verify')
const states = ['contract-check', 'key-check', 'signature-check', 'lean-check']
let latestRun = 0

function mark(id, message, state = '') {
  const element = byId(id)
  element.textContent = message
  element.dataset.state = state
}

function hex(bytes) {
  return Array.from(new Uint8Array(bytes), byte => byte.toString(16).padStart(2, '0')).join('')
}

async function sha256(bytes) {
  return hex(await crypto.subtle.digest('SHA-256', bytes))
}

function unpackBase64(value, length) {
  const binary = atob(value)
  if (binary.length !== length || btoa(binary) !== value) throw new Error('Invalid signature or key encoding.')
  return Uint8Array.from(binary, letter => letter.charCodeAt(0))
}

async function readBytes(name) {
  const response = await fetch('./evidence/' + name + '.json', { cache: 'no-store' })
  if (!response.ok) throw new Error('Could not load the evidence file ' + name + '.json.')
  return new Uint8Array(await response.arrayBuffer())
}

function asJson(bytes) {
  return JSON.parse(decoder.decode(bytes))
}

async function report(name) {
  try {
    const bytes = await readBytes(name)
    return await sha256(bytes) === reportPins?.[name] ? asJson(bytes) : null
  } catch { return null }
}

async function selectedReceipt(id) {
  const original = id === 'final' || id === 'tampered-winner'
  const bytes = await readBytes(original ? 'final' : id)
  if (original && await sha256(bytes) !== finalPin) throw new Error('The original receipt differs from the published example.')
  if (id !== 'tampered-winner') return bytes
  const edited = asJson(bytes)
  edited.observation.winner = 'ridge'
  return encoder.encode(JSON.stringify(edited, null, 2) + '\n')
}

async function signatureMatches(rawKey, receipt) {
  if (receipt.schema !== 'foundra-aura/sports-receipt/v1' ||
      !receipt.observation || Object.keys(receipt.observation).length !== resultFields.length ||
      !resultFields.every(field => Object.hasOwn(receipt.observation, field))) {
    throw new Error('The result uses an unexpected format.')
  }
  const key = await crypto.subtle.importKey('raw', rawKey, 'Ed25519', false, ['verify'])
  const tuple = resultFields.map(field => receipt.observation[field])
  const bytes = encoder.encode('foundra-aura/sports-source-observation/v1\n' + JSON.stringify(tuple))
  return crypto.subtle.verify('Ed25519', key, unpackBase64(receipt.signature, 64), bytes)
}

function renderLean(id, validSignature, receiptHash, replay) {
  const row = replay?.schema === 'foundra-aura/sports-demo-replay/v1' && replay.contractSha256 === contractPin &&
    Array.isArray(replay.cases) && replay.cases.find(item => item.id === id && item.receiptSha256 === receiptHash)
  const consistent = row && row.signature === (validSignature ? 'verified' : 'rejected') &&
    row.leanVerdict === fixtureDecisions[id] && validSignature === (row.leanVerdict !== null)
  const compared = replay?.comparison
  if (consistent && compared?.invalidEvidenceCases === 3 && compared.baselineConclusionsOnInvalidEvidence === 3 &&
      compared.verifiedConclusionsOnInvalidEvidence === 0) {
    mark('benchmark', 'In three invalid-evidence tests, reading only the final status and winner produced three decisions. The verified oracle produced zero.')
    byId('benchmark').hidden = false
  }
  if (!validSignature) {
    mark('verdict', 'Signature rejected')
    mark('interpretation', 'The result failed the check against the source key pinned in the contract.')
  }
  if (!consistent) {
    mark('lean-check', 'No matching report')
    if (validSignature) {
      mark('verdict', 'Signature verified')
      mark('interpretation', 'The browser verified the publisher. A matching Lean replay report is unavailable.')
    }
    return
  }
  mark('lean-check', validSignature ? row.leanVerdict : 'Stopped before Lean', validSignature ? 'pass' : '')
  if (validSignature) {
    const decisions = {
      yes: ['Harbor wins', 'Lean returned yes for the selected team in this fictional game.'],
      pending: ['Game still in progress', 'Lean returned pending. The signed update leaves the winner open.'],
      unresolved: ['Result unresolved', 'The signed result belongs to a different event. Lean leaves this game unresolved.']
    }
    const [title, detail] = decisions[row.leanVerdict]
    mark('verdict', title)
    mark('interpretation', detail)
  }
  if (['yes', 'no', 'pending'].includes(row.winnerOnly)) {
    mark('comparison', 'Reading only the final status and winner would say “' + row.winnerOnly + '” for Harbor.')
    byId('comparison').hidden = false
  }
}

function validRailReport(rail, anchor) {
  const checks = ['originalMatches', 'alteredReceiptRejected', 'overwriteRejected', 'sealedAccountUnchanged']
  return rail?.schema === 'foundra-aura/sports-solana-execution/v1' && rail.network === 'local-litesvm' &&
    rail.contractSha256 === contractPin && rail.receiptSha256 === finalPin && rail.verdict === 'yes' &&
    rail.anchorSha256 === anchor && typeof rail.accountDataHex === 'string' &&
    /^0100000000000000[0-9a-f]{128}$/.test(rail.accountDataHex) && rail.accountDataHex.endsWith(anchor) &&
    checks.every(check => rail.checks?.[check] === true)
}

async function renderRail() {
  try {
    const [contract, final, replay, rail] = await Promise.all([
      readBytes('contract'), readBytes('final'), report('sports-lean-replay'), report('sports-solana-execution')
    ])
    const contractHash = await sha256(contract)
    const receiptHash = await sha256(final)
    const row = replay?.schema === 'foundra-aura/sports-demo-replay/v1' && replay.contractSha256 === contractHash &&
      Array.isArray(replay.cases) && replay.cases.find(item => item.id === 'final' && item.receiptSha256 === receiptHash &&
        item.signature === 'verified' && item.leanVerdict === 'yes')
    if (!row || contractHash !== contractPin || receiptHash !== finalPin) throw new Error()
    const commitment = encoder.encode('foundra-aura/sports-proof-anchor/v1\n' +
      JSON.stringify([contractHash, receiptHash, row.leanVerdict]))
    const anchor = await sha256(commitment)
    if (!validRailReport(rail, anchor)) throw new Error()
    mark('rail-status', 'Sealed fingerprint matches', 'pass')
    mark('rail-detail', 'This browser recomputed the fingerprint. The local execution report records a rejected overwrite.')
    mark('rail-digest', anchor)
    byId('rail-fingerprint').hidden = false
  } catch {
    mark('rail-status', 'Solana replay unverified')
    mark('rail-detail', 'A matching set of evidence and execution reports is required to check the sealed record.')
    byId('rail-fingerprint').hidden = true
  }
}

async function run() {
  const request = ++latestRun
  const id = choice.value
  submit.disabled = true
  document.querySelector('.checks').setAttribute('aria-busy', 'true')
  mark('case-description', descriptions[id])
  mark('verdict', 'Checking evidence…')
  mark('interpretation', 'Reading the contract and signed result.')
  states.forEach(field => mark(field, 'Waiting'))
  byId('comparison').hidden = true
  byId('benchmark').hidden = true
  byId('submitted').hidden = true
  let current = 'contract-check'
  try {
    const [contractBytes, receiptBytes, replay] = await Promise.all([
      readBytes('contract'), selectedReceipt(id), report('sports-lean-replay')
    ])
    if (await sha256(contractBytes) !== contractPin) throw new Error('The contract differs from its published fingerprint.')
    const contract = asJson(contractBytes)
    if (contract.schema !== 'foundra-aura/sports-contract/v1') throw new Error('Unsupported contract schema.')
    if (request !== latestRun) return
    mark('contract-check', 'Matches', 'pass')
    current = 'key-check'
    const key = unpackBase64(contract.publicKey, 32)
    if (await sha256(key) !== contract.terms.keyId) throw new Error('The source key differs from the fingerprint in the contract.')
    if (request !== latestRun) return
    mark('key-check', 'Matches', 'pass')
    current = 'signature-check'
    const receipt = asJson(receiptBytes)
    mark('submitted-result', decoder.decode(receiptBytes))
    byId('submitted').hidden = false
    const valid = await signatureMatches(key, receipt)
    const receiptHash = await sha256(receiptBytes)
    if (request !== latestRun) return
    mark('signature-check', valid ? 'Verified' : 'Rejected', valid ? 'pass' : 'fail')
    renderLean(id, valid, receiptHash, replay)
  } catch (error) {
    if (request !== latestRun) return
    mark(current, 'Unverified', 'fail')
    mark('verdict', 'Could not verify')
    const message = error.name === 'NotSupportedError' ? 'This browser does not support Ed25519 signature checks. Open the replay reports below.' : error.message
    mark('interpretation', message || 'Read the evidence files and try again.')
  } finally {
    if (request === latestRun) {
      submit.disabled = false
      document.querySelector('.checks').setAttribute('aria-busy', 'false')
    }
  }
}

if (!window.crypto?.subtle) {
  mark('verdict', 'Browser verification unavailable')
  mark('interpretation', 'Open this page over HTTPS in a current browser, or use the evidence files below.')
  mark('rail-status', 'Browser verification unavailable')
  document.querySelector('.checks').setAttribute('aria-busy', 'false')
} else {
  choice.disabled = false
  choice.addEventListener('change', run)
  submit.addEventListener('click', run)
  void run()
  void renderRail()
}
