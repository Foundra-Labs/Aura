import { createHash } from 'node:crypto'
import { copyFile, mkdir, readFile, readdir, writeFile } from 'node:fs/promises'
import { join } from 'node:path'
import { fileURLToPath } from 'node:url'
import assert from 'node:assert/strict'

const root = fileURLToPath(new URL('../', import.meta.url))
const build = join(root, 'build')
const output = join(build, 'public-oracle')
const fixtures = join(root, 'fixtures', 'sports-oracle-demo')
const sha256 = bytes => createHash('sha256').update(bytes).digest('hex')
const reports = {}
for (const name of ['sports-lean-replay', 'sports-solana-execution']) {
  reports[name] = await readFile(join(build, `${name}.json`))
}
const lean = JSON.parse(reports['sports-lean-replay'])
const solana = JSON.parse(reports['sports-solana-execution'])
const contractHash = sha256(await readFile(join(fixtures, 'contract.json')))
assert.equal(lean.contractSha256, contractHash, 'Lean replay belongs to another contract')
assert.equal(lean.cases.find(row => row.id === 'final')?.receiptSha256,
  sha256(await readFile(join(fixtures, 'final.json'))), 'Lean replay belongs to another receipt')

assert.equal(solana.network, 'local-litesvm')
assert.equal(solana.contractSha256, contractHash)
assert.equal(solana.receiptSha256, lean.cases.find(row => row.id === 'final').receiptSha256)
assert.equal(solana.verdict, lean.cases.find(row => row.id === 'final').leanVerdict)
assert.equal(solana.programSha256, sha256(await readFile(join(build, 'sports-receipt-anchor.so'))))
for (const name of ['originalMatches', 'alteredReceiptRejected', 'overwriteRejected', 'sealedAccountUnchanged']) {
  assert.equal(solana.checks[name], true, `Missing Solana execution check: ${name}`)
}

// Keep the entire public site within an explicit list of static files.
const files = new Map()
for (const name of ['index.html', 'oracle.css', 'oracle.mjs']) {
  files.set(name, join(root, 'public-oracle', name))
}
for (const name of ['contract', 'final', 'in-progress', 'wrong-signer', 'other-event']) {
  files.set(`evidence/${name}.json`, join(fixtures, `${name}.json`))
}
for (const name of ['sports-lean-replay', 'sports-solana-execution']) {
  files.set(`evidence/${name}.json`, join(build, `${name}.json`))
}
await mkdir(join(output, 'evidence'), { recursive: true })
const evidencePaths = await readdir(output, { recursive: true, withFileTypes: true })
for (const item of evidencePaths) {
  const path = join(item.parentPath, item.name)
  const relative = path.slice(output.length + 1)
  const allowed = relative === 'evidence' ? item.isDirectory() : item.isFile() && files.has(relative)
  assert.ok(allowed, `Unexpected entry in public build: ${relative}`)
}
const marker = '/* compiled-report-pins */ null'
const module = await readFile(files.get('oracle.mjs'), 'utf8')
assert.ok(module.split(marker).length === 2, 'Expected one report pin marker')
const pins = Object.fromEntries(Object.entries(reports).map(([name, bytes]) => [name, sha256(bytes)]))
for (const [relative, source] of files) {
  const destination = join(output, relative)
  if (relative === 'oracle.mjs') await writeFile(destination, module.replace(marker, JSON.stringify(pins)))
  else await copyFile(source, destination)
}
console.log(`Packaged ${files.size} public files at build/public-oracle`)
