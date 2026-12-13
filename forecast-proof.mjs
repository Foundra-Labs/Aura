import { readFileSync } from 'node:fs';
import { setTimeout as delay } from 'node:timers/promises';
import { address, createDefaultRpcTransport, createSolanaRpc, createSolanaRpcFromTransport,
  getBase58Encoder, signature } from '@solana/kit';
import { publishReceiptInstruction, verifyReceiptAnchor } from './client.mjs';
import {
  decodeForecast, decodeMarket, initializeMarket, OUTCOME, publishForecast, resolveMarket, sha256,
} from './forecast-client.mjs';

const devnetGenesis = 'EtWTRABZaYq6iMfeYKouRu166VU2xqa1wcaWoxPkrZBG';
const finalized = { commitment: 'finalized', encoding: 'json', maxSupportedTransactionVersion: 0 };

function pacedTransport(url) {
  const send = createDefaultRpcTransport({ url });
  let nextRequestAt = 0;
  return async request => {
    for (let retry = 0; ; retry++) {
      const now = Date.now();
      const next = Math.max(now, nextRequestAt);
      nextRequestAt = next + 1000;
      if (next > now) await delay(next - now, undefined, { signal: request.signal });
      try {
        return await send(request);
      } catch (error) {
        if (error.context?.statusCode !== 429 || retry >= 3) throw error;
        const retryAfter = error.context.headers?.get('retry-after');
        const receivedAt = Date.now();
        const retryAt = /^\d+$/.test(retryAfter ?? '') ? receivedAt + 1000 * Number(retryAfter) : Date.parse(retryAfter);
        nextRequestAt = Math.max(nextRequestAt, Number.isFinite(retryAt) ? retryAt : receivedAt + 5000);
      }
    }
  };
}

export async function connectDevnet({ paceRequests = false } = {}) {
  const url = 'https://api.devnet.solana.com';
  const rpc = paceRequests ? createSolanaRpcFromTransport(pacedTransport(url)) : createSolanaRpc(url);
  if (await rpc.getGenesisHash().send({ abortSignal: AbortSignal.timeout(10_000) }) !== devnetGenesis) {
    throw new Error('The RPC did not identify as Solana devnet.');
  }
  return rpc;
}

export function outcomeEvidence(termsText, publication, slot) {
  const terms = JSON.parse(termsText);
  if (terms.rule !== 'aura-receipt-cutoff-v1' || slot >= BigInt(terms.deadline)) {
    throw new Error('The rule requires a matching receipt before the resolution deadline.');
  }
  const outcome = slot < BigInt(terms.close) ? 'yes' : 'no';
  const bytes = Buffer.from(JSON.stringify({ rule: terms.rule, termsSha256: sha256(termsText).toString('hex'),
    transaction: publication, slot: slot.toString(), outcome }) + '\n');
  return { outcome, digest: sha256(bytes) };
}

async function account(rpc, accountAddress) {
  const { value } = await rpc.getAccountInfo(address(accountAddress), { encoding: 'base64', commitment: 'finalized' })
    .send({ abortSignal: AbortSignal.timeout(10_000) });
  if (!value || value.executable) throw new Error('Missing finalized data account ' + accountAddress);
  return { exists: true, executable: false, programAddress: value.owner, data: Buffer.from(value.data[0], 'base64') };
}

async function readInstruction(rpc, transactionId, expected) {
  const result = await rpc.getTransaction(signature(transactionId), finalized).send({ abortSignal: AbortSignal.timeout(10_000) });
  if (result?.meta?.err !== null || result.transaction.signatures[0] !== transactionId) {
    throw new Error('Expected a successful finalized transaction ' + transactionId);
  }
  const { accountKeys, instructions } = result.transaction.message;
  const candidates = instructions.filter(ix => accountKeys[Number(ix.programIdIndex)] === expected.programAddress);
  const [ix] = candidates;
  if (candidates.length !== 1 || ix.accounts.length !== expected.accounts.length ||
      ix.accounts.some((index, i) => accountKeys[Number(index)] !== expected.accounts[i].address) ||
      !Buffer.from(getBase58Encoder().encode(ix.data)).equals(expected.data)) {
    throw new Error('Unexpected program instruction in ' + transactionId);
  }
  return result.slot;
}

const asAccount = publicKey => ({ address: address(publicKey) });

export async function verifyForecast(report, rpc) {
  const { termsText, receiptText, opened, forecasts, publication, resolution } = report;
  const terms = JSON.parse(termsText);
  const { market, program, oracle, receiptProgram, receipt, publisher } = terms;
  const close = BigInt(terms.close);
  const deadline = BigInt(terms.deadline);
  const receiptBytes = Buffer.from(receiptText);
  if (terms.rule !== 'aura-receipt-cutoff-v1' || sha256(receiptBytes).toString('hex') !== terms.receiptSha256 ||
      !Array.isArray(forecasts) || forecasts.length !== 2 || new Set(forecasts.map(f => f.forecaster)).size !== 2 ||
      new Set(forecasts.map(f => f.outcome)).size !== 2 || forecasts.some(f => !Object.hasOwn(OUTCOME, f.outcome))) {
    throw new Error('The proof needs matching receipt bytes and two distinct test participants with opposite forecasts.');
  }
  const [marketAccount, anchor, openSlot, publicationSlot] = await Promise.all([
    account(rpc, market), account(rpc, receipt),
    readInstruction(rpc, opened, initializeMarket(program, asAccount(market), asAccount(oracle), close, deadline, termsText)),
    readInstruction(rpc, publication, publishReceiptInstruction(receiptProgram, asAccount(receipt), asAccount(publisher), receiptBytes)),
  ]);
  if (marketAccount.programAddress !== program || !verifyReceiptAnchor(anchor, receiptProgram, publisher, receiptBytes)) {
    throw new Error('The market owner or receipt anchor differs from the committed terms.');
  }
  const expected = outcomeEvidence(termsText, publication, publicationSlot);
  const saved = decodeMarket(marketAccount.data);
  if (saved.close !== close || saved.deadline !== deadline || saved.oracle !== oracle || openSlot >= close ||
      saved.status !== OUTCOME[expected.outcome] || !saved.termsDigest.equals(sha256(termsText)) ||
      !saved.evidenceDigest.equals(expected.digest)) {
    throw new Error('The finalized market does not match the independently reconstructed result.');
  }
  const resolutionSlot = await readInstruction(rpc, resolution,
    resolveMarket(program, market, asAccount(oracle), OUTCOME[expected.outcome], expected.digest));
  if (resolutionSlot < close || resolutionSlot >= deadline || publicationSlot >= resolutionSlot) {
    throw new Error('The resolution or publication falls outside the required sequence.');
  }
  const forecastSlots = await Promise.all(forecasts.map(async ({ record, forecaster, outcome, transaction }) => {
    const [value, slot] = await Promise.all([account(rpc, record), readInstruction(rpc, transaction,
      publishForecast(program, asAccount(record), market, asAccount(forecaster), OUTCOME[outcome]))]);
    const forecast = decodeForecast(value.data);
    if (value.programAddress !== program || forecast.market !== market || forecast.forecaster !== forecaster ||
        forecast.outcome !== OUTCOME[outcome] || slot < openSlot || slot >= publicationSlot || slot >= close) {
      throw new Error('A forecast did not match the original record or was published too late.');
    }
    return slot.toString();
  }));
  return { verified: true, cluster: 'devnet', market, outcome: expected.outcome, forecastSlots,
    publicationSlot: publicationSlot.toString(), closeSlot: close.toString(), resolutionSlot: resolutionSlot.toString(),
    evidenceSha256: expected.digest.toString('hex') };
}

if (import.meta.main) {
  try {
    if (process.argv.length !== 3) throw new Error('Usage: node forecast-proof.mjs aura-devnet-proof.json');
    const report = JSON.parse(readFileSync(process.argv[2], 'utf8'));
    console.log(JSON.stringify(await verifyForecast(report, await connectDevnet()), null, 2));
  } catch (error) {
    console.error(error.message);
    process.exitCode = 1;
  }
}
