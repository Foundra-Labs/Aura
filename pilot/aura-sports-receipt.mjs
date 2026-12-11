import { createHash, createPublicKey, verify } from 'node:crypto'
import { readFile } from 'node:fs/promises'
import { spawnSync } from 'node:child_process'
import { fileURLToPath, pathToFileURL } from 'node:url'
import { resolve } from 'node:path'

const CONTRACT = 'foundra-aura/sports-contract/v1'
const RECEIPT = 'foundra-aura/sports-receipt/v1'
const DOMAIN = Buffer.from('foundra-aura/sports-source-observation/v1\n', 'ascii')
const SPKI_ED25519 = Buffer.from('302a300506032b6570032100', 'hex')
const HEX = /^[a-f0-9]{64}$/
const ID = /^[A-Za-z0-9][A-Za-z0-9._:/-]{0,127}$/
const STATUSES = ['scheduled', 'inProgress', 'postponed', 'contested', 'cancelled', 'abandoned', 'draw', 'final']
const BASE = ['sourceId', 'keyId', 'eventId', 'edition', 'revision', 'participants']
const TERM_FIELDS = ['ruleVersion', ...BASE, 'selection', 'notBefore', 'notAfter']
const RESULT_FIELDS = [...BASE, 'publishedAt', 'status', 'winner']
const REPO_ROOT = fileURLToPath(new URL('../', import.meta.url))

function requireValue(condition, message) {
  if (!condition) throw new Error(message)
}

function fields(value, names, label) {
  requireValue(value !== null && typeof value === 'object' && !Array.isArray(value) &&
    Object.keys(value).length === names.length && names.every(key => Object.hasOwn(value, key)),
  'Unexpected fields in ' + label)
}

function parseRecord(bytes, label) {
  requireValue(Buffer.isBuffer(bytes) && bytes.length > 0 && bytes.length <= 131072, 'Invalid ' + label + ' size')
  const text = new TextDecoder('utf-8', { fatal: true, ignoreBOM: true }).decode(bytes)
  const value = JSON.parse(text)
  // JSON.parse accepts repeated names. Reject them before any other implementation
  // sees the data; strings may contain escaped quotes, braces, or escaped key names.
  const stack = []
  for (const token of text.matchAll(/("(?:[^"\\]|\\.)*")\s*(:)?|[[\]{}]/gs)) {
    if (token[2] === ':') {
      const key = JSON.parse(token[1])
      const seen = stack.at(-1)
      requireValue(seen instanceof Set && !seen.has(key), 'Duplicate field in ' + label)
      seen.add(key)
    } else if (token[0] === '{' || token[0] === '[') {
      stack.push(token[0] === '{' ? new Set() : null)
    } else if (token[0] === '}' || token[0] === ']') {
      stack.pop()
    }
  }
  return value
}

function identifier(value) {
  return typeof value === 'string' && ID.test(value)
}

function natural(value) {
  return Number.isSafeInteger(value) && value >= 0 && !Object.is(value, -0)
}

function base64(value, length, label) {
  requireValue(typeof value === 'string', 'Invalid ' + label)
  const bytes = Buffer.from(value, 'base64')
  requireValue(bytes.length === length && bytes.toString('base64') === value, 'Invalid ' + label)
  return bytes
}

function commonShape(data) {
  requireValue([data.sourceId, data.eventId, data.edition].every(identifier), 'Invalid source, event or edition')
  requireValue(typeof data.keyId === 'string' && HEX.test(data.keyId), 'Invalid key identifier')
  requireValue(natural(data.revision), 'Invalid revision')
  const ids = data.participants
  requireValue(Array.isArray(ids) && ids.length >= 2 && ids.length <= 128 &&
    ids.every(identifier) && new Set(ids).size === ids.length, 'Invalid participant roster')
}

function resultShape(observation) {
  fields(observation, RESULT_FIELDS, 'observation')
  commonShape(observation)
  requireValue(natural(observation.publishedAt) && STATUSES.includes(observation.status), 'Invalid time or status')
  requireValue(observation.winner === '' || identifier(observation.winner), 'Invalid winner identifier')
}

// The signer covers the following ordered JSON tuple, encoded as UTF-8, prefixed
// by DOMAIN. All IDs use ASCII, times are integer Unix seconds. Participants
// preserve their original order. There is no wager or wallet ID in the message.
export function observationSigningBytes(observation) {
  resultShape(observation)
  const tuple = RESULT_FIELDS.map(name => observation[name])
  return Buffer.concat([DOMAIN, Buffer.from(JSON.stringify(tuple), 'utf8')])
}

export function sha256(bytes) {
  return createHash('sha256').update(bytes).digest('hex')
}

// The digest must come from an independent contract commitment. Reading a digest
// shipped with an untrusted terms/receipt bundle would establish no authority.
export function verifiedLeanInput(expectedDigest, contractBytes, receiptBytes = null) {
  requireValue(typeof expectedDigest === 'string' && HEX.test(expectedDigest), 'Expected the independently committed SHA-256')
  requireValue(Buffer.isBuffer(contractBytes) && sha256(contractBytes) === expectedDigest, 'Contract commitment mismatch')
  const contract = parseRecord(contractBytes, 'contract')
  fields(contract, ['schema', 'publicKey', 'terms'], 'contract')
  requireValue(contract.schema === CONTRACT, 'Unsupported contract schema')
  const terms = contract.terms
  fields(terms, TERM_FIELDS, 'terms')
  commonShape(terms)
  requireValue(terms.ruleVersion === 'participant-wins-v1' && terms.participants.includes(terms.selection),
    'Invalid rule or selection')
  requireValue(natural(terms.notBefore) && natural(terms.notAfter) && terms.notBefore <= terms.notAfter, 'Invalid edition window')
  const rawKey = base64(contract.publicKey, 32, 'Ed25519 source key')
  requireValue(sha256(rawKey) === terms.keyId, 'Source key fingerprint mismatch')
  if (receiptBytes === null) return { terms, observation: null }

  const receipt = parseRecord(receiptBytes, 'receipt')
  fields(receipt, ['schema', 'observation', 'signature'], 'receipt')
  requireValue(receipt.schema === RECEIPT, 'Unsupported receipt schema')
  const signed = observationSigningBytes(receipt.observation)
  const signature = base64(receipt.signature, 64, 'Ed25519 signature')
  const key = createPublicKey({ key: Buffer.concat([SPKI_ED25519, rawKey]), format: 'der', type: 'spki' })
  requireValue(verify(null, signed, key, signature), 'Result signature rejected')
  // A signature authenticates the publisher's statement only. The Lean
  // evaluator decides event/edition/roster matching, finality and the outcome.
  return { terms, observation: receipt.observation }
}

async function main(argv) {
  const bridge = argv[0] === '--verified-input'
  const args = bridge ? argv.slice(1) : argv
  requireValue(args.length === 2 || args.length === 3,
    'Usage: node pilot/aura-sports-receipt.mjs [--verified-input] COMMITTED_SHA256 CONTRACT.json [RECEIPT.json]')
  const [digest, contractFile, resultFile] = args
  const data = verifiedLeanInput(digest, await readFile(contractFile), resultFile ? await readFile(resultFile) : null)
  const input = JSON.stringify(data) + '\n'
  if (bridge) {
    process.stdout.write(input)
    return
  }
  const result = spawnSync('lake', ['env', 'lean', '--run', 'AuraSportsOracleCLI.lean'], {
    cwd: REPO_ROOT, input, encoding: 'utf8', timeout: 60_000, maxBuffer: 65536
  })
  if (result.error) throw result.error
  requireValue(result.status === 0, 'Lean evaluation failed; run lake build Foundra.AuraSportsOracle first')
  const verdict = result.stdout.trim()
  requireValue(['yes', 'no', 'void', 'pending', 'unresolved'].includes(verdict), 'Unexpected Lean output')
  process.stdout.write(verdict + '\n')
}

if (process.argv[1] && pathToFileURL(resolve(process.argv[1])).href === import.meta.url) {
  main(process.argv.slice(2)).catch(error => {
    process.stderr.write('Sports receipt: ' + error.message + '\n')
    process.exitCode = 1
  })
}

