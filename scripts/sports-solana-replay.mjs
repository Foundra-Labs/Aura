import assert from 'node:assert/strict'
import { readFile, writeFile } from 'node:fs/promises'
import { getCreateAccountInstruction } from '@solana-program/system'
import {
  appendTransactionMessageInstructions, createTransactionMessage, generateKeyPairSigner,
  lamports, pipe, setTransactionMessageFeePayerSigner, signTransactionMessageWithSigners
} from '@solana/kit'
import { FailedTransactionMetadata, LiteSVM } from 'litesvm'
import { publishReceiptInstruction, RECEIPT_ACCOUNT_SIZE, verifyReceiptAnchor } from '../client.mjs'
import { sha256 } from '../pilot/aura-sports-receipt.mjs'
import { replaySportsDemo } from './sports-oracle-demo.mjs'

// Contract, original signed result bytes and actual Lean verdict are one commitment.
// The account publisher is an ephemeral local signer, distinct from the source signer.
function anchorPayload(contractHash, receiptHash, verdict) {
  const tuple = JSON.stringify([contractHash, receiptHash, verdict])
  return Buffer.from('foundra-aura/sports-proof-anchor/v1\n' + tuple, 'utf8')
}

async function replay() {
  const verified = await replaySportsDemo()
  const final = verified.cases.find(entry => entry.id === 'final')
  const changed = verified.cases.find(entry => entry.id === 'tampered-winner')
  assert.equal(final.signature, 'verified')
  assert.equal(final.leanVerdict, 'yes')
  assert.equal(changed.signature, 'rejected')
  assert.notEqual(final.receiptSha256, changed.receiptSha256)
  const original = anchorPayload(verified.contractSha256, final.receiptSha256, final.leanVerdict)
  const altered = anchorPayload(verified.contractSha256, changed.receiptSha256, final.leanVerdict)

  const binary = await readFile(new URL('../build/sports-receipt-anchor.so', import.meta.url))
  const svm = new LiteSVM().withSigverify(true)
  const [program, publisher, receipt, control] = await Promise.all(
    Array.from({ length: 4 }, () => generateKeyPairSigner()))
  svm.addProgram(program.address, binary)
  svm.airdrop(publisher.address, lamports(50_000_000n))
  const rent = svm.minimumBalanceForRentExemption(BigInt(RECEIPT_ACCOUNT_SIZE))

  async function submit(instructions) {
    const tx = await pipe(createTransactionMessage({ version: 0 }),
      msg => setTransactionMessageFeePayerSigner(publisher, msg),
      msg => svm.setTransactionMessageLifetimeUsingLatestBlockhash(msg),
      msg => appendTransactionMessageInstructions(instructions, msg),
      signTransactionMessageWithSigners)
    const result = svm.sendTransaction(tx)
    svm.expireBlockhash()
    return result
  }

  function requireSuccess(result) {
    assert.ok(!(result instanceof FailedTransactionMetadata), result.toString())
    return result
  }

  const create = signer => getCreateAccountInstruction({ payer: publisher, newAccount: signer,
    programAddress: program.address, space: BigInt(RECEIPT_ACCOUNT_SIZE), lamports: rent })
  const publish = (signer, bytes) => publishReceiptInstruction(program.address, signer, publisher, bytes)
  requireSuccess(await submit([create(receipt), create(control)]))
  const initialWrite = requireSuccess(await submit([publish(receipt, original)]))
  const sealed = svm.getAccount(receipt.address)
  const originalBytes = Buffer.from(sealed.data)
  assert.equal(verifyReceiptAnchor(sealed, program.address, publisher.address, original), true)
  assert.equal(verifyReceiptAnchor(sealed, program.address, publisher.address, altered), false)
  assert.equal(verifyReceiptAnchor(sealed, program.address, control.address, original), false)
  assert.equal(verifyReceiptAnchor(sealed, control.address, publisher.address, original), false)

  // Positive control: the exact altered digest can be written under the same
  // program and publisher to a fresh account. The sealed account must refuse it.
  requireSuccess(await submit([publish(control, altered)]))
  assert.equal(verifyReceiptAnchor(svm.getAccount(control.address), program.address, publisher.address, altered), true)
  const overwrite = await submit([publish(receipt, altered)])
  assert.ok(overwrite instanceof FailedTransactionMetadata, 'A sealed record accepted an overwrite')
  const overwriteError = overwrite.err()
  assert.equal(overwriteError.index, 0, 'Rejection must come from the anchor instruction')
  assert.match(overwriteError.toString(), /\bAccountAlreadyInitialized\b/)
  const after = svm.getAccount(receipt.address)
  assert.deepEqual(Buffer.from(after.data), originalBytes)
  assert.equal(verifyReceiptAnchor(after, program.address, publisher.address, original), true)

  return {
    schema: 'foundra-aura/sports-solana-execution/v1', network: 'local-litesvm',
    contractSha256: verified.contractSha256, receiptSha256: final.receiptSha256,
    verdict: final.leanVerdict, anchorSha256: sha256(original), programSha256: sha256(binary),
    programAddress: program.address, publisherAddress: publisher.address, receiptAddress: receipt.address,
    accountDataHex: originalBytes.toString('hex'), writeComputeUnits: Number(initialWrite.computeUnitsConsumed()),
    overwriteError: overwriteError.toString(),
    checks: { originalMatches: true, alteredReceiptRejected: true, overwriteRejected: true, sealedAccountUnchanged: true }
  }
}

const args = process.argv.slice(2)
assert.ok(args.length === 0 || (args.length === 2 && args[0] === '--report' && args[1]),
  'Usage: node scripts/sports-solana-replay.mjs [--report FILE]')
const report = JSON.stringify(await replay(), null, 2) + '\n'
if (args.length) await writeFile(args[1], report)
process.stdout.write(report)
