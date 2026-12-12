import * as sdk from '@solana/addresses';
import { AURA_PROOF_MARKET_SIZE, createAuraProofMarketCodec, hashAuraDocument,
  verifyAuraProgram } from '../aura-proof-market-codec.mjs';
import { boardWagerDeadlines, getBoardWagerEvent, makeBoardWagerTerms } from './aura-board-wager.mjs';
import { PROOF_MARKET_BINARY_SHA256, PROOF_MARKET_PROGRAM } from './aura-market-deployment.js';
import { DEVNET_GENESIS } from './direct-chain.js';
import { toBase64 } from './direct-wire.js';

export const anchorageEventId = 'weather-us-ak-2026-12-13';
const event = getBoardWagerEvent(anchorageEventId);
const codec = createAuraProofMarketCodec(sdk);
const addressEncoder = sdk.getAddressEncoder();
const system = '11111111111111111111111111111111';
const maximumMatches = 16;
const finalized = { commitment: 'finalized', encoding: 'base64' };

const equalBytes = (left, right) => left.length === right.length && left.every((byte, index) => byte === right[index]);
const address = value => typeof value === 'string' && value !== system && sdk.isAddress(value);

function filter(offset, bytes) {
  return { memcmp: { offset, encoding: 'base64', bytes: toBase64(bytes) } };
}

function snapshotSlot(snapshot, floor = 0) {
  const slot = snapshot?.context?.slot;
  if (!Number.isSafeInteger(slot) || slot < floor || !Object.hasOwn(snapshot, 'value')) {
    throw new Error('Anchorage discovery needs a complete finalized devnet observation.');
  }
  return slot;
}

function sameSchedule(record, observedSlot) {
  // Board tickets use a 750-slot acceptance window and a 400 ms estimated cutoff slot.
  const origin = record.acceptBy - 750n;
  if (origin < 0n || origin > BigInt(observedSlot)) return false;
  const resolve = BigInt(Date.parse(event.resolvesAfter));
  const first = Number(resolve - (record.cutoff - origin) * 400n);
  const last = Math.min(first + 399, Date.parse(event.closesAt) - 600_000);
  if (!Number.isSafeInteger(first) || first <= 0 || first > last) return false;
  try {
    const maximum = boardWagerDeadlines(event, origin, first);
    const minimum = boardWagerDeadlines(event, origin, last);
    return record.cutoff === maximum.cutoff && record.cutoff === minimum.cutoff &&
      record.reportBy >= minimum.reportBy && record.reportBy <= maximum.reportBy;
  } catch {
    return false;
  }
}

async function decodeAccount(pubkey, account) {
  if (!address(pubkey) || account?.executable !== false ||
      !Array.isArray(account.data) || account.data.length !== 2 ||
      typeof account.data[0] !== 'string' || account.data[0].length !== 576 ||
      !Number.isSafeInteger(account.lamports) || account.lamports < 0) {
    throw new Error('Invalid Anchorage market account data.');
  }
  const record = await codec.readAccount(PROOF_MARKET_PROGRAM, pubkey, account);
  if (record.status === 'funded' && BigInt(account.lamports) < record.yesStake + record.noStake) {
    throw new Error('Anchorage market escrow does not cover its recorded stakes.');
  }
  return record;
}

function matchesRoster(record, reporters) {
  return record.publishers.every((publisher, index) => publisher === reporters[index]);
}

export async function discoverAnchorageMarket({ request, reporters, now = Date.now(), market } = {}) {
  if (typeof request !== 'function' || !event || !Number.isSafeInteger(now) ||
      now < Date.parse(event.resolvesAfter) ||
      !Array.isArray(reporters) || reporters.length !== 3 || new Set(reporters).size !== 3 ||
      !Array.from(reporters).every(address) || (market !== undefined && !address(market))) {
    throw new Error('Use the configured Anchorage event, its exact reporter roster and the resolved observation window.');
  }
  if (await request('getGenesisHash', []) !== DEVNET_GENESIS) {
    throw new Error('Anchorage market discovery requires Solana devnet.');
  }

  const variants = await Promise.all([false, true].map(async publicQuote => {
    const termsDocument = await makeBoardWagerTerms(event, { publicQuote });
    return { termsDocument, termsHash: await hashAuraDocument(termsDocument) };
  }));
  let verificationFloor = 0;
  const matches = [];
  const include = (record, variant, observedSlot) => matches.push({
    market: record.market, record, termsDocument: variant.termsDocument, observedSlot,
  });

  if (market !== undefined) {
    const snapshot = await request('getAccountInfo', [market, finalized]);
    const observedSlot = snapshotSlot(snapshot);
    verificationFloor = observedSlot;
    if (snapshot.value !== null) {
      const record = await decodeAccount(market, snapshot.value);
      const variant = variants.find(item => equalBytes(item.termsHash, record.termsHash));
      if (variant && matchesRoster(record, reporters) && sameSchedule(record, observedSlot)) {
        include(record, variant, observedSlot);
      }
    }
  } else {
    const rosterAndVersion = new Uint8Array(104);
    reporters.forEach((reporter, index) => rosterAndVersion.set(addressEncoder.encode(reporter), index * 32));
    new DataView(rosterAndVersion.buffer).setBigUint64(96, 3n, true);
    const funded = Uint8Array.of(1, 0, 0, 0, 0, 0, 0, 0);
    const seen = new Set();
    for (const variant of variants) {
      const snapshot = await request('getProgramAccounts', [PROOF_MARKET_PROGRAM, {
        ...finalized, withContext: true, ...(verificationFloor && { minContextSlot: verificationFloor }),
        filters: [{ dataSize: AURA_PROOF_MARKET_SIZE }, filter(0, funded),
          filter(120, variant.termsHash), filter(184, rosterAndVersion)],
      }]);
      const observedSlot = snapshotSlot(snapshot, verificationFloor);
      verificationFloor = observedSlot;
      if (!Array.isArray(snapshot.value)) throw new Error('Invalid Anchorage program accounts response.');
      if (snapshot.value.length > maximumMatches) return { status: 'ambiguous', observedSlot };
      for (const { pubkey, account } of snapshot.value) {
        if (seen.has(pubkey)) throw new Error('Duplicate Anchorage account in the finalized observation.');
        seen.add(pubkey);
        const record = await decodeAccount(pubkey, account);
        if (record.status !== 'funded' || !equalBytes(record.termsHash, variant.termsHash) ||
            !matchesRoster(record, reporters)) throw new Error('The finalized account failed the Anchorage discovery filters.');
        if (sameSchedule(record, observedSlot)) include(record, variant, observedSlot);
      }
    }
  }

  if (!matches.length) return { status: 'none', observedSlot: verificationFloor };
  if (matches.length > 1) {
    return { status: 'ambiguous', candidates: matches.map(candidate => candidate.market).sort(), observedSlot: verificationFloor };
  }
  await verifyAuraProgram(sdk, PROOF_MARKET_PROGRAM, async account => {
    const snapshot = await request('getAccountInfo', [account, { ...finalized, minContextSlot: verificationFloor }]);
    snapshotSlot(snapshot, verificationFloor);
    return snapshot.value;
  }, PROOF_MARKET_BINARY_SHA256);
  return { status: 'unique', ...matches[0] };
}
