import * as sdk from '@solana/kit';
import { sha256 } from './forecast-client.mjs';
import { createAuraProofMarketCodec } from './aura-proof-market-codec.mjs';

export { AURA_PROOF_MARKET_SIZE, AURA_CHALLENGE_MARKET_SIZE } from './aura-proof-market-codec.mjs';
const codec = createAuraProofMarketCodec(sdk);

function documentHash(document) {
  if ((typeof document !== 'string' && !(document instanceof Uint8Array)) || Buffer.byteLength(document) === 0) {
    throw new Error('Provide the exact nonempty document bytes.');
  }
  return sha256(Buffer.from(document));
}

export async function prepareAuraProofMarket(input) {
  const market = await codec.prepare(input);
  return { ...market, opening: Buffer.from(market.opening), termsHash: Buffer.from(market.termsHash),
    nonce: Buffer.from(market.nonce) };
}

function nodeInstruction(instruction) {
  return { ...instruction, data: Buffer.from(instruction.data) };
}

export function fundAuraProofMarket(market, rentDeposit) {
  return nodeInstruction(codec.fund(market, rentDeposit));
}

export function reportAuraProofMarket(market, publisher, outcome, evidenceDocument) {
  return nodeInstruction(codec.report(market, publisher, outcome, documentHash(evidenceDocument)));
}

export function challengeAuraProofMarket(market, challenger, outcome, evidenceDocument) {
  return nodeInstruction(codec.challenge(market, challenger, outcome, documentHash(evidenceDocument)));
}

export function reviewAuraProofMarket(market, reviewer, outcome, evidenceDocument) {
  return nodeInstruction(codec.review(market, reviewer, outcome, documentHash(evidenceDocument)));
}

export function closeAuraProofMarket(market) {
  return nodeInstruction(codec.close(market));
}

function nodeRecord(record) {
  const withBuffer = item => item && { ...item, evidenceHash: Buffer.from(item.evidenceHash) };
  return { ...record, termsHash: Buffer.from(record.termsHash), nonce: Buffer.from(record.nonce),
    reports: record.reports.map(withBuffer), quorum: withBuffer(record.quorum),
    ...(record.reviewers && { proposal: withBuffer(record.proposal), challenges: record.challenges.map(withBuffer),
      reviews: record.reviews.map(withBuffer) }) };
}

export async function decodeAuraProofMarket(program, market, bytes) {
  return nodeRecord(await codec.decode(program, market, Buffer.from(bytes)));
}

export async function readAuraProofMarket(rpc, program, market) {
  const { context, value } = await rpc.getAccountInfo(sdk.address(market), { commitment: 'finalized', encoding: 'base64' }).send();
  return nodeRecord(await codec.readAccount(program, market, value, context?.slot ?? null));
}

export function matchesAuraProofTerms(market, document) {
  return documentHash(document).equals(market.termsHash);
}

export function matchesAuraProofEvidence(market, document) {
  return Boolean(market.quorum && documentHash(document).equals(market.quorum.evidenceHash));
}
