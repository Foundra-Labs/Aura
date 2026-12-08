import { AccountRole, getAddressDecoder, getAddressEncoder } from '@solana/kit';
import { sha256 } from './forecast-client.mjs';

export const CONDITIONAL_ACCOUNT_SIZE = 280;

const writable = address => ({ address, role: AccountRole.WRITABLE });
const readonly = address => ({ address, role: AccountRole.READONLY });
const writableSigner = signer => ({ address: signer.address, role: AccountRole.WRITABLE_SIGNER, signer });
const readonlySigner = signer => ({ address: signer.address, role: AccountRole.READONLY_SIGNER, signer });

function words(...fields) {
  const bytes = Buffer.alloc(fields.length * 8);
  fields.forEach((value, index) => bytes.writeBigUInt64LE(value, index * 8));
  return bytes;
}

export function initializeConditionalAction(programAddress, record, approver, condition, backup) {
  const encoder = getAddressEncoder();
  return {
    programAddress, accounts: [writableSigner(record), readonlySigner(approver)],
    data: Buffer.concat([
      words(1n, condition.cutoff, backup.expiry, backup.cap),
      encoder.encode(condition.receiptProgram), encoder.encode(condition.receipt), encoder.encode(condition.publisher),
      sha256(condition.receiptBytes), encoder.encode(backup.delegate), sha256(backup.actionBytes),
    ]),
  };
}

export function admitConditionalReceipt(programAddress, record, receipt) {
  return { programAddress, accounts: [writable(record), readonly(receipt)], data: words(2n) };
}

export function releaseBackupAction(programAddress, record) {
  return { programAddress, accounts: [writable(record)], data: words(3n) };
}

export function claimBackupAction(programAddress, record, delegate, amount, actionBytes) {
  return {
    programAddress, accounts: [writable(record), readonlySigner(delegate)],
    data: Buffer.concat([words(4n, amount), sha256(actionBytes)]),
  };
}

export function decodeConditionalAction(data) {
  const bytes = Buffer.from(data);
  if (bytes.length !== CONDITIONAL_ACCOUNT_SIZE) throw new Error('Invalid conditional action account size.');
  const status = ['', 'waiting', 'delivered', 'available', 'claimed'][Number(bytes.readBigUInt64LE(0))];
  if (!status) throw new Error('Invalid conditional action status.');
  const decoder = getAddressDecoder();
  return {
    status, cutoff: bytes.readBigUInt64LE(8), expiry: bytes.readBigUInt64LE(16), cap: bytes.readBigUInt64LE(24),
    amount: bytes.readBigUInt64LE(32), decisionSlot: bytes.readBigUInt64LE(40), claimSlot: bytes.readBigUInt64LE(48),
    approver: decoder.decode(bytes.subarray(56, 88)), receiptProgram: decoder.decode(bytes.subarray(88, 120)),
    receipt: decoder.decode(bytes.subarray(120, 152)), publisher: decoder.decode(bytes.subarray(152, 184)),
    receiptDigest: bytes.subarray(184, 216), delegate: decoder.decode(bytes.subarray(216, 248)),
    actionDigest: bytes.subarray(248, 280),
  };
}
