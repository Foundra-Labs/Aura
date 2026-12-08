import { createHash } from 'node:crypto';

export const SHARE_FORMAT = 'foundra-aura/range-source/v1';

export function rangeObservationId(feed, unit, sampleSlot) {
  return createHash('sha256')
    .update(JSON.stringify(['foundra-aura/range-observation/v1', feed, unit, BigInt(sampleSlot).toString()]))
    .digest();
}

export function rangeObservationPayload(observationId, lower, upper) {
  const id = Buffer.from(observationId);
  if (id.length !== 32 || id.every(byte => byte === 0)) throw new Error('Expected a nonzero 32-byte observation ID.');
  const bounds = Buffer.alloc(16);
  bounds.writeBigUInt64LE(BigInt(lower), 0);
  bounds.writeBigUInt64LE(BigInt(upper), 8);
  return Buffer.concat([Buffer.from('AURARNG1'), id, bounds]);
}
