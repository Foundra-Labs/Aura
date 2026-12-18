import * as sdk from '@solana/kit';
import { createAuraIndependentMarketCodec } from './aura-proof-market-codec.mjs';

export { AURA_INDEPENDENT_MARKET_SIZE } from './aura-proof-market-codec.mjs';
export { reportAuraProofMarket, challengeAuraProofMarket, reviewAuraProofMarket } from './aura-proof-market-client.mjs';

const codec = createAuraIndependentMarketCodec(sdk);

// Use getMinimumBalanceForRentExemption(0) for walletReserve. Both signers
// commit to that amount as part of the opening terms and the V5 PDA.
export async function prepareAuraIndependentMarket(input) {
  const value = await codec.prepare(input);
  return { ...value, opening: Buffer.from(value.opening), termsHash: Buffer.from(value.termsHash),
    nonce: Buffer.from(value.nonce) };
}

function instruction(ix) {
  return { ...ix, data: Buffer.from(ix.data) };
}

export function fundAuraIndependentMarket(market, rentDeposit) {
  return instruction(codec.fund(market, rentDeposit));
}

export function finalizeAuraIndependentMarket(market) {
  return instruction(codec.finalize(market));
}

export function releaseAuraIndependentMarket(market, side) {
  return instruction(codec.release(market, side));
}

function nodeRecord(record) {
  const withHash = item => item && { ...item, evidenceHash: Buffer.from(item.evidenceHash) };
  return { ...record, termsHash: Buffer.from(record.termsHash), nonce: Buffer.from(record.nonce),
    reports: record.reports.map(withHash), proposal: withHash(record.proposal), quorum: withHash(record.quorum),
    challenges: record.challenges.map(withHash), reviews: record.reviews.map(withHash) };
}

export async function decodeAuraIndependentMarket(program, market, bytes) {
  return nodeRecord(await codec.decode(program, market, Buffer.from(bytes)));
}

export async function readAuraIndependentMarket(rpc, program, market) {
  const { context, value } = await rpc.getAccountInfo(sdk.address(market),
    { commitment: 'finalized', encoding: 'base64' }).send();
  return nodeRecord(await codec.readAccount(program, market, value, context.slot));
}
