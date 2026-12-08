import { createHash } from 'node:crypto';
import { AccountRole, getAddressDecoder } from '@solana/kit';

export const MARKET_SIZE = 120;
export const FORECAST_SIZE = 80;
export const OUTCOME = Object.freeze({ yes: 2n, no: 3n });

export function sha256(bytes) {
  return createHash('sha256').update(bytes).digest();
}

function encode(words, tail = Buffer.alloc(0)) {
  const bytes = Buffer.alloc(words.length * 8 + tail.length);
  words.forEach((word, i) => bytes.writeBigUInt64LE(word, i * 8));
  Buffer.from(tail).copy(bytes, words.length * 8);
  return bytes;
}

const writable = address => ({ address, role: AccountRole.WRITABLE });
const readonly = address => ({ address, role: AccountRole.READONLY });
const writableSigner = signer => ({ address: signer.address, role: AccountRole.WRITABLE_SIGNER, signer });
const readonlySigner = signer => ({ address: signer.address, role: AccountRole.READONLY_SIGNER, signer });

export function initializeMarket(programAddress, market, oracle, close, deadline, termsBytes) {
  return {
    programAddress, accounts: [writableSigner(market), readonlySigner(oracle)],
    data: encode([1n, close, deadline], sha256(termsBytes)),
  };
}

export function publishForecast(programAddress, record, market, forecaster, outcome) {
  return {
    programAddress, accounts: [writableSigner(record), readonly(market), readonlySigner(forecaster)],
    data: encode([2n, outcome]),
  };
}

export function resolveMarket(programAddress, market, oracle, outcome, evidenceDigest) {
  if (evidenceDigest.length !== 32) throw new Error('Use a 32-byte evidence digest.');
  return {
    programAddress, accounts: [writable(market), readonlySigner(oracle)],
    data: encode([3n, outcome], evidenceDigest),
  };
}

export function voidMarket(programAddress, market) {
  return { programAddress, accounts: [writable(market)], data: encode([4n]) };
}

export function decodeMarket(data) {
  const bytes = Buffer.from(data);
  if (bytes.length !== MARKET_SIZE) throw new Error('Invalid market account size.');
  const status = bytes.readBigUInt64LE(0);
  if (status < 1n || status > 4n) throw new Error('Invalid market status.');
  return {
    status, close: bytes.readBigUInt64LE(8), deadline: bytes.readBigUInt64LE(16),
    oracle: getAddressDecoder().decode(bytes.subarray(24, 56)),
    termsDigest: bytes.subarray(56, 88), evidenceDigest: bytes.subarray(88, 120),
  };
}

export function decodeForecast(data) {
  const bytes = Buffer.from(data);
  if (bytes.length !== FORECAST_SIZE || bytes.readBigUInt64LE(0) !== 1n) throw new Error('Invalid forecast account.');
  const decoder = getAddressDecoder();
  return { market: decoder.decode(bytes.subarray(8, 40)), forecaster: decoder.decode(bytes.subarray(40, 72)),
    outcome: bytes.readBigUInt64LE(72) };
}
