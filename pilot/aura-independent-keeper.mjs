// Permissionless V5 keeper for one devnet market. No beneficiary signature,
// rent top-up, bundled releases or automatic resubmission of a signed action.
import { readFile } from 'node:fs/promises';
import { setTimeout as delay } from 'node:timers/promises';
import { parseArgs } from 'node:util';
import * as sdk from '@solana/kit';
import { createAuraIndependentMarketCodec, verifyAuraProgram } from '../aura-proof-market-codec.mjs';
import { createDevnetRequest, DEVNET_GENESIS } from './direct-chain.js';

export const V5_BINARY_SHA256 = '1a90c756c404378d0b2904884770197e776a91b1c5b28aac5470f948863a2260';
const codec = createAuraIndependentMarketCodec(sdk);

async function send(request, payer, maxFee, instruction) {
  const { value } = await request('getLatestBlockhash', [{ commitment: 'confirmed' }]);
  const message = sdk.pipe(sdk.createTransactionMessage({ version: 0 }),
    m => sdk.setTransactionMessageFeePayerSigner(payer, m),
    m => sdk.setTransactionMessageLifetimeUsingBlockhash({
      blockhash: sdk.blockhash(value.blockhash), lastValidBlockHeight: BigInt(value.lastValidBlockHeight),
    }, m),
    m => sdk.appendTransactionMessageInstruction(instruction, m));
  const base64 = Buffer.from(sdk.compileTransaction(message).messageBytes).toString('base64');
  const { value: fee } = await request('getFeeForMessage', [base64, { commitment: 'confirmed' }]);
  if (!Number.isSafeInteger(fee) || fee < 0 || fee > maxFee) throw new Error('Fee quote unavailable or over cap.');
  const tx = await sdk.signTransactionMessageWithSigners(message);
  const signature = await request('sendTransaction', [sdk.getBase64EncodedWireTransaction(tx),
    { encoding: 'base64', skipPreflight: false, preflightCommitment: 'confirmed', maxRetries: 2 }]);
  if (signature !== sdk.getSignatureFromTransaction(tx)) throw new Error('Unexpected transaction signature.');
  return signature;
}

export async function runIndependentKeeper({ program, market, request, watch = false, payer, maxFee,
  pause = delay, emit = step => console.log(JSON.stringify(step)) }) {
  if (!program || !market || !sdk.isAddress(program) || !sdk.isAddress(market)) {
    throw new Error('Supply --program and --market addresses.');
  }
  if (payer && (!Number.isSafeInteger(maxFee) || maxFee < 1)) throw new Error('Set a positive per-transaction fee cap.');
  if (await request('getGenesisHash', []) !== DEVNET_GENESIS) throw new Error('Solana devnet required.');

  let slot = 0;
  async function read(key) {
    const { value, context } = await request('getAccountInfo', [key, {
      commitment: 'finalized', minContextSlot: slot, encoding: 'base64',
    }]);
    if (!Number.isSafeInteger(context?.slot) || context.slot < slot) throw new Error('Stale finalized snapshot.');
    slot = context.slot;
    return value;
  }
  async function verify() {
    const { deploymentSlot } = await verifyAuraProgram(sdk, program, read, V5_BINARY_SHA256);
    if (deploymentSlot > BigInt(slot)) throw new Error('Inconsistent deployment slot.');
  }
  await verify();
  const attempted = new Set();
  const submitted = new Set();
  let polls = 0;
  for (;;) {
    const account = await read(market);
    const record = await codec.readAccount(program, market, account, slot);
    const state = { program, market, slot, status: record.status, closeAt: String(record.closeAt) };
    if (!record.payout && BigInt(slot) < record.closeAt) {
      if (!watch) return { ...state, action: 'wait' };
      await pause(15_000);
      continue;
    }
    const pending = record.payout ? ['yes', 'no'].filter(side => !record.released[side]) : ['finalize'];
    if (!pending.length) return { ...state, action: 'settled' };
    if (!payer) return { ...state, action: 'ready', pending };
    const action = pending.find(step => !attempted.has(step));
    if (!action) {
      // Observe settlement on the finalized bank. Neither a returned signature
      // nor an RPC error establishes the state of either payment.
      if (!pending.some(step => submitted.has(step)) || ++polls > 30) {
        throw new Error('Unconfirmed actions: ' + pending.join(', ') + '. Check finalized state before retrying.');
      }
      await pause(3_000);
      continue;
    }
    await verify();
    const instruction = action === 'finalize' ? codec.finalize(record) : codec.release(record, action);
    attempted.add(action);
    polls = 0;
    try {
      const signature = await send(request, payer, maxFee, instruction);
      submitted.add(action);
      emit({ ...state, action, signature });
    } catch (error) {
      // Re-read before the other release even if this send failed or raced another keeper.
      emit({ ...state, action, error: error.message });
    }
  }
}

async function main() {
  const { values } = parseArgs({ options: {
    program: { type: 'string' }, market: { type: 'string' }, watch: { type: 'boolean' },
    submit: { type: 'boolean' }, keypair: { type: 'string' }, 'max-fee-lamports': { type: 'string' },
  } });
  const cap = values['max-fee-lamports'];
  let payer;
  if (values.submit) {
    if (!values.keypair || !/^[1-9][0-9]{0,8}$/.test(cap ?? '')) {
      throw new Error('Submission requires --keypair and a positive --max-fee-lamports.');
    }
    const secret = JSON.parse(await readFile(values.keypair, 'utf8'));
    if (!Array.isArray(secret) || secret.length !== 64 || secret.some(b => !Number.isInteger(b) || b < 0 || b > 255)) {
      throw new Error('Use a local 64-byte devnet payer keypair.');
    }
    payer = await sdk.createKeyPairSignerFromBytes(Uint8Array.from(secret));
  } else if (values.keypair !== undefined || cap !== undefined) {
    throw new Error('Payer options require explicit --submit.');
  }
  const result = await runIndependentKeeper({ program: values.program, market: values.market, watch: values.watch,
    request: createDevnetRequest(), payer, maxFee: Number(cap) });
  console.log(JSON.stringify(result));
}

if (import.meta.main) main().catch(error => {
  console.error(error.message);
  process.exitCode = 1;
});
