import * as sdk from '@solana/addresses';
import { createAuraProofMarketCodec, hashAuraDocument, verifyAuraProgram } from '../aura-proof-market-codec.mjs';
import { PROOF_MARKET_BINARY_SHA256, PROOF_MARKET_PROGRAM } from './aura-market-deployment.js';

export const auraDevnetGenesis = 'EtWTRABZaYq6iMfeYKouRu166VU2xqa1wcaWoxPkrZBG';
const config = { commitment: 'finalized', encoding: 'base64' };
const codec = createAuraProofMarketCodec(sdk);
const hex = bytes => Array.from(bytes, byte => byte.toString(16).padStart(2, '0')).join('');

export function isAuraMarketAddress(value) {
  return typeof value === 'string' && sdk.isAddress(value);
}

function settlementRecord(record, observedSlot) {
  if (BigInt(observedSlot) < record.finalSlot) throw new Error('The finalized Aura settlement slot could not be verified.');
  return {
    market: record.market, program: record.program, binarySha256: PROOF_MARKET_BINARY_SHA256,
    state: record.status, outcome: record.quorum?.outcome ?? null,
    settlementSlot: String(record.finalSlot), observedSlot: String(observedSlot),
    termsSha256: hex(record.termsHash), evidenceSha256: record.quorum ? hex(record.quorum.evidenceHash) : null,
    publisherCount: record.quorum?.publishers.length ?? 0,
    payoutLamports: { yes: String(record.payout.yesAmount), no: String(record.payout.noAmount) },
    verification: 'pinned-program-and-finalized-account',
  };
}

export async function readAuraSettlement(market, rpc) {
  if (await rpc('getGenesisHash', []) !== auraDevnetGenesis) throw new Error('The Aura devnet proof is unavailable.');
  const snapshot = await rpc('getAccountInfo', [market, config]);
  if (snapshot.value?.owner !== PROOF_MARKET_PROGRAM) return { status: 'not_found' };
  const getAccount = async key => (await rpc('getAccountInfo', [key, config])).value;
  await verifyAuraProgram(sdk, PROOF_MARKET_PROGRAM, getAccount, PROOF_MARKET_BINARY_SHA256);
  const record = await codec.readAccount(PROOF_MARKET_PROGRAM, market, snapshot.value);
  if (!record.payout) return { status: 'pending' };
  if (!Number.isSafeInteger(snapshot.context?.slot)) {
    throw new Error('The finalized Aura settlement slot could not be verified.');
  }
  return { status: 'settled', settlement: settlementRecord(record, snapshot.context.slot) };
}

export async function readPublicAuraWagers(markets, rpc) {
  if (!markets.length) return [];
  if (await rpc('getGenesisHash', []) !== auraDevnetGenesis) throw new Error('The Aura devnet board is unavailable.');
  const snapshot = await rpc('getMultipleAccounts', [markets, config]);
  const slot = snapshot.context?.slot;
  if (!Number.isSafeInteger(slot) || slot < 0 || !Array.isArray(snapshot.value) || snapshot.value.length !== markets.length) {
    throw new Error('The finalized Aura wager accounts are unavailable.');
  }
  const getAccount = async key => (await rpc('getAccountInfo', [key, config])).value;
  await verifyAuraProgram(sdk, PROOF_MARKET_PROGRAM, getAccount, PROOF_MARKET_BINARY_SHA256);
  const wagers = await Promise.all(snapshot.value.map(async (account, index) => {
    if (account?.owner !== PROOF_MARKET_PROGRAM) return null;
    const record = await codec.readAccount(PROOF_MARKET_PROGRAM, markets[index], account);
    if (record.payout) return settlementRecord(record, slot);
    return {
      market: record.market, state: record.status, observedSlot: String(slot),
      cutoffSlot: String(record.cutoff), reportBySlot: String(record.reportBy),
      stakeLamports: { yes: String(record.yesStake), no: String(record.noStake) },
      verification: 'pinned-program-and-finalized-account',
    };
  }));
  return wagers.filter(Boolean);
}

export async function readPublishedAuraMarket(example, rpc) {
  if (example?.program !== PROOF_MARKET_PROGRAM || !isAuraMarketAddress(example.market)) {
    throw new Error('The Aura devnet proof is unavailable.');
  }
  const { settlement } = await readAuraSettlement(example.market, rpc);
  const termsHash = hex(await hashAuraDocument(example.terms));
  const evidenceHash = hex(await hashAuraDocument(example.evidence));
  if (!settlement || termsHash !== settlement.termsSha256 || evidenceHash !== settlement.evidenceSha256 ||
      settlement.settlementSlot !== example.finalSlot || settlement.payoutLamports.yes !== example.payout?.yesAmount ||
      settlement.payoutLamports.no !== example.payout?.noAmount) {
    throw new Error('The Aura proof package differs from the finalized record.');
  }
  return { ...settlement, title: JSON.parse(example.terms).question, proofPath: '/markets/example.json' };
}
