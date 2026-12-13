import { AccountRole } from '@solana/kit';
import { SYSTEM_PROGRAM_ADDRESS } from '@solana-program/system';
import { openChallenge, settleChallenge, voidChallenge } from './head-to-head-client.mjs';

export { acceptChallenge, CHALLENGE_SIZE, decodeChallenge } from './head-to-head-client.mjs';

export function fundChallenge(program, record, maker, taker, offer) {
  const instruction = openChallenge(program, record, maker, taker, offer);
  const [recordMeta, makerMeta, evidence] = instruction.accounts;
  return { ...instruction, accounts: [recordMeta, { ...makerMeta, role: AccountRole.WRITABLE_SIGNER }, evidence,
    { address: SYSTEM_PROGRAM_ADDRESS, role: AccountRole.READONLY }] };
}

export function settleAndPay(program, record, relayer, evidence) {
  const instruction = settleChallenge(program, record, relayer, evidence);
  const [recordMeta, relayerMeta, evidenceMeta] = instruction.accounts;
  return { ...instruction, accounts: [recordMeta, { ...relayerMeta, role: AccountRole.WRITABLE_SIGNER }, evidenceMeta] };
}

export function voidAndRefund(program, record, maker) {
  const instruction = voidChallenge(program, record);
  return { ...instruction, accounts: [...instruction.accounts, { address: maker, role: AccountRole.WRITABLE }] };
}
