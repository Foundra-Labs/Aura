import { readFile } from 'node:fs/promises';
import { setTimeout as delay } from 'node:timers/promises';
import { parseArgs } from 'node:util';
import * as sdk from '@solana/kit';
import { PROOF_MARKET_PROGRAM, PROOF_MARKET_BINARY_SHA256 } from './aura-market-deployment.js';
import { quoteSettlementStep, runSettlementStep } from './aura-settlement-step.mjs';

async function submitter(values, chain, request) {
  if (!values.submit) return undefined;
  if (!values.keypair || !/^[1-9][0-9]{0,8}$/.test(values['max-fee-lamports'] ?? '')) {
    throw new Error('Submitting requires a dedicated devnet relayer keypair and --max-fee-lamports.');
  }
  const secret = JSON.parse(await readFile(values.keypair, 'utf8'));
  if (!Array.isArray(secret) || secret.length !== 64 || secret.some(byte => !Number.isInteger(byte) || byte < 0 || byte > 255)) {
    throw new Error('Use a local 64-byte Solana devnet keypair file.');
  }
  const relayer = await sdk.createKeyPairSignerFromBytes(Uint8Array.from(secret));
  const cap = Number(values['max-fee-lamports']);
  return market => chain.close(market, relayer.address, async transaction => {
    const message = sdk.getBase64Decoder().decode(transaction.messageBytes);
    const fee = (await request('getFeeForMessage', [message, { commitment: 'confirmed' }])).value;
    if (!Number.isSafeInteger(fee) || fee < 0 || fee > cap) throw new Error('The quoted devnet transaction fee exceeds the keeper cap or is unavailable.');
    const [signatures] = await relayer.signTransactions([transaction]);
    return { ...transaction, signatures: { ...transaction.signatures, ...signatures } };
  });
}

try {
  const { values } = parseArgs({ options: {
    market: { type: 'string' }, watch: { type: 'boolean' }, submit: { type: 'boolean' },
    'quote-fee-payer': { type: 'string' }, keypair: { type: 'string' }, 'max-fee-lamports': { type: 'string' },
  } });
  if (!values.market || !sdk.isAddress(values.market)) throw new Error('Provide one v3 devnet market address with --market.');
  const quotePayer = values['quote-fee-payer'];
  if (quotePayer !== undefined && (!sdk.isAddress(quotePayer) || values.submit)) {
    throw new Error('Use --quote-fee-payer with a public devnet address in read-only mode.');
  }
  if (!values.submit && (values.keypair || values['max-fee-lamports'])) {
    throw new Error('A relayer keypair and fee cap are used only with explicit --submit.');
  }
  globalThis.solanaWeb3 = sdk;
  const [{ createMarketChain }, { createDevnetRequest }] = await Promise.all([
    import('../build/direct-site/markets/aura-market-chain.js'), import('./direct-chain.js'),
  ]);
  const request = createDevnetRequest();
  const chain = createMarketChain(PROOF_MARKET_PROGRAM, request, PROOF_MARKET_BINARY_SHA256);
  const submit = await submitter(values, chain, request);
  for (;;) {
    const step = quotePayer === undefined
      ? await runSettlementStep(chain, values.market, submit)
      : await quoteSettlementStep(chain, values.market, quotePayer);
    console.log(JSON.stringify(step));
    if (!values.watch || step.action !== 'wait') break;
    await delay(15_000);
  }
} catch (error) {
  console.error(error.message);
  process.exitCode = 1;
}
