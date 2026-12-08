import { randomBytes } from 'node:crypto';
import { AccountRole, getAddressDecoder, getAddressEncoder } from '@solana/kit';
import { OUTCOME, sha256 } from './forecast-client.mjs';

export const CHALLENGE_SIZE = 256;
const PRIVATE_TERMS_DOMAIN = Buffer.from('foundra-aura/private-challenge/v1\0');
const PRIVATE_TERMS_SALT_SIZE = 32;

const writable = address => ({ address, role: AccountRole.WRITABLE });
const readonly = address => ({ address, role: AccountRole.READONLY });
const writableSigner = signer => ({ address: signer.address, role: AccountRole.WRITABLE_SIGNER, signer });
const readonlySigner = signer => ({ address: signer.address, role: AccountRole.READONLY_SIGNER, signer });

function words(...fields) {
  const bytes = Buffer.alloc(fields.length * 8);
  fields.forEach((value, index) => bytes.writeBigUInt64LE(value, index * 8));
  return bytes;
}

function encodeOffer(opcode, party, offer) {
  const encoder = getAddressEncoder();
  const digest = offer.termsBytes === undefined ? Buffer.from(offer.termsDigest) : sha256(offer.termsBytes);
  if (digest.length !== 32) throw new Error('Use a 32-byte terms digest.');
  return Buffer.concat([
    words(opcode, offer.makerChoice, offer.acceptBy, offer.cutoff, offer.resolveBy, offer.oracleFee),
    encoder.encode(party), encoder.encode(offer.verifier), digest,
  ]);
}

export function openChallenge(programAddress, record, maker, taker, offer) {
  return {
    programAddress, accounts: [writableSigner(record), readonlySigner(maker), readonly(offer.evidence)],
    data: encodeOffer(1n, taker, offer),
  };
}

export function acceptChallenge(programAddress, record, taker, maker, expectedOffer) {
  return {
    programAddress, accounts: [writable(record), readonlySigner(taker), readonly(expectedOffer.evidence)],
    data: encodeOffer(2n, maker, expectedOffer),
  };
}

export function settleChallenge(programAddress, record, oracle, evidence) {
  return {
    programAddress, accounts: [writable(record), readonlySigner(oracle), readonly(evidence)], data: words(3n),
  };
}

export function voidChallenge(programAddress, record) {
  return { programAddress, accounts: [writable(record)], data: words(4n) };
}

export function preparePrivateTerms(terms) {
  const bytes = Buffer.from(terms);
  if (bytes.length === 0) throw new Error('Private terms must contain a proof rule.');
  return Buffer.concat([PRIVATE_TERMS_DOMAIN, randomBytes(PRIVATE_TERMS_SALT_SIZE), bytes]);
}

export function readPrivateTerms(privateTerms, committedDigest) {
  const bytes = Buffer.from(privateTerms);
  const payloadOffset = PRIVATE_TERMS_DOMAIN.length + PRIVATE_TERMS_SALT_SIZE;
  if (bytes.length <= payloadOffset || !bytes.subarray(0, PRIVATE_TERMS_DOMAIN.length).equals(PRIVATE_TERMS_DOMAIN) ||
    !sha256(bytes).equals(Buffer.from(committedDigest))) throw new Error('Invitation terms do not match the challenge.');
  return bytes.subarray(payloadOffset);
}

export function decodeChallenge(data) {
  const bytes = Buffer.from(data);
  if (bytes.length !== CHALLENGE_SIZE) throw new Error('Invalid challenge account size.');
  const status = ['', 'offered', 'accepted', 'yes', 'no', 'void'][Number(bytes.readBigUInt64LE(0))];
  const choice = bytes.readBigUInt64LE(8);
  if (!status || (choice !== OUTCOME.yes && choice !== OUTCOME.no)) throw new Error('Invalid challenge state.');
  const decoder = getAddressDecoder();
  const maker = decoder.decode(bytes.subarray(48, 80));
  const taker = decoder.decode(bytes.subarray(80, 112));
  const settled = status === 'yes' || status === 'no';
  return {
    status, makerChoice: choice, acceptBy: bytes.readBigUInt64LE(16), cutoff: bytes.readBigUInt64LE(24),
    resolveBy: bytes.readBigUInt64LE(32), decisionSlot: bytes.readBigUInt64LE(40), maker, taker,
    verifier: decoder.decode(bytes.subarray(112, 144)), evidence: decoder.decode(bytes.subarray(144, 176)),
    termsDigest: bytes.subarray(176, 208), oracleFee: bytes.readBigUInt64LE(208),
    oracleCredit: bytes.readBigUInt64LE(216), oracle: settled ? decoder.decode(bytes.subarray(224, 256)) : null,
    winner: settled ? (OUTCOME[status] === choice ? maker : taker) : null,
  };
}
