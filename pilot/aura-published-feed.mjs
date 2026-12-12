import * as sdk from '@solana/addresses';
import { createAuraProofMarketCodec, hashAuraDocument, verifyAuraProgram } from '../aura-proof-market-codec.mjs';
import { PROOF_MARKET_BINARY_SHA256, PROOF_MARKET_PROGRAM } from './aura-market-deployment.js';

export const auraDevnetGenesis = 'EtWTRABZaYq6iMfeYKouRu166VU2xqa1wcaWoxPkrZBG';
const config = { commitment: 'finalized', encoding: 'base64' };
const codec = createAuraProofMarketCodec(sdk);
const hex = bytes => Array.from(bytes, byte => byte.toString(16).padStart(2, '0')).join('');

export function isAuraMarketAddress(value) {
  return typeof value === 'string' && value.length >= 32 && value.length <= 44 && sdk.isAddress(value);
}

function finalizedConfig(minimumSlot) {
  return minimumSlot === undefined ? config : { ...config, minContextSlot: minimumSlot };
}

function finalizedSlot(snapshot, minimumSlot = 0) {
  const slot = snapshot?.context?.slot;
  if (!Number.isSafeInteger(slot) || slot < minimumSlot || !Object.hasOwn(snapshot, 'value')) {
    throw new Error('Expected a finalized Solana account snapshot.');
  }
  return slot;
}

function isAuraAccount(account) {
  if (account === null) return false;
  if (!isAuraMarketAddress(account?.owner)) throw new Error('Invalid finalized Solana account.');
  return account.owner === PROOF_MARKET_PROGRAM;
}

async function verifySnapshotProgram(rpc, slot) {
  let minimumSlot = slot;
  const getAccount = async key => {
    const snapshot = await rpc('getAccountInfo', [key, finalizedConfig(minimumSlot)]);
    minimumSlot = finalizedSlot(snapshot, minimumSlot);
    return snapshot.value;
  };
  const { deploymentSlot } = await verifyAuraProgram(sdk, PROOF_MARKET_PROGRAM, getAccount, PROOF_MARKET_BINARY_SHA256);
  if (deploymentSlot > BigInt(slot)) throw new Error('The pinned Aura program postdates the account snapshot.');
}

export function settlementRecord(record, observedSlot) {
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

export function withPublishedProof(settlement, terms) {
  const { question } = JSON.parse(terms);
  if (typeof question !== 'string' || !question.trim()) throw new Error('The Aura proof package has no question.');
  return { ...settlement, title: question, proofPath: '/markets/example.json' };
}

export async function readAuraSettlement(market, rpc, minimumSlot) {
  const snapshot = await rpc('getAccountInfo', [market, finalizedConfig(minimumSlot)]);
  const slot = finalizedSlot(snapshot, minimumSlot);
  if (!isAuraAccount(snapshot.value)) return { status: 'not_found' };
  await verifySnapshotProgram(rpc, slot);
  const record = await codec.readAccount(PROOF_MARKET_PROGRAM, market, snapshot.value, slot);
  if (!record.payout) return { status: 'pending' };
  return { status: 'settled', settlement: settlementRecord(record, slot) };
}

export async function readPublicAuraWagers(markets, rpc, minimumSlot) {
  const snapshot = await rpc('getMultipleAccounts', [markets, finalizedConfig(minimumSlot)]);
  const slot = finalizedSlot(snapshot, minimumSlot);
  if (!Array.isArray(snapshot.value) || snapshot.value.length !== markets.length) {
    throw new Error('The finalized Aura wager accounts are unavailable.');
  }
  const owned = snapshot.value.map(isAuraAccount);
  if (owned.includes(true)) await verifySnapshotProgram(rpc, slot);
  const values = await Promise.all(snapshot.value.map(async (account, index) => {
    if (!owned[index]) return null;
    const record = await codec.readAccount(PROOF_MARKET_PROGRAM, markets[index], account, slot);
    if (record.payout) return settlementRecord(record, slot);
    return {
      market: record.market, state: record.status, observedSlot: String(slot),
      cutoffSlot: String(record.cutoff), reportBySlot: String(record.reportBy),
      stakeLamports: { yes: String(record.yesStake), no: String(record.noStake) },
      verification: 'pinned-program-and-finalized-account',
    };
  }));
  return { slot, values: values.filter(Boolean) };
}

export async function readPublishedAuraMarket(example, rpc, minimumSlot) {
  if (example?.program !== PROOF_MARKET_PROGRAM || !isAuraMarketAddress(example.market)) {
    throw new Error('The Aura devnet proof is unavailable.');
  }
  const { settlement } = await readAuraSettlement(example.market, rpc, minimumSlot);
  const termsHash = hex(await hashAuraDocument(example.terms));
  const evidenceHash = hex(await hashAuraDocument(example.evidence));
  if (!settlement || termsHash !== settlement.termsSha256 || evidenceHash !== settlement.evidenceSha256 ||
      settlement.settlementSlot !== example.finalSlot || settlement.payoutLamports.yes !== example.payout?.yesAmount ||
      settlement.payoutLamports.no !== example.payout?.noAmount) {
    throw new Error('The Aura proof package differs from the finalized record.');
  }
  return withPublishedProof(settlement, example.terms);
}
