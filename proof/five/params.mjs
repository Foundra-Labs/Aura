// Public, reproducible simulation identities only. Never fund any of them.
import * as sdk from '@solana/kit';
import { createHash } from 'node:crypto';

export const sha = bytes => createHash('sha256').update(bytes).digest();
export const encode = key => Buffer.from(sdk.getAddressEncoder().encode(key.address));
export const addresses = keys => keys.map(key => key.address);
export const seeded = seed => sdk.createKeyPairSignerFromPrivateKeyBytes(new Uint8Array(32).fill(seed));
const list = (start, n) => Promise.all(Array.from({ length: n }, (_, i) => seeded(start + i)));

export const [programKey, yes, no, payer, sink, event, journal] = await list(121, 7);
export const program = programKey.address;
export const publishers = await list(58, 3);
export const reviewers = await list(61, 3);
export const sources = await list(64, 3);
export const observers = await list(67, 9);
export const earned = await list(76, 3);
export const boards = await list(79, 3);
export const earnedProgramKey = await seeded(88);
export const termsDocument = JSON.stringify({
  schema: 'Aura evidence enforcement v11',
  program, event: event.address, journal: journal.address,
  question: 'Did A finish synthetic match #17 with more points than B?',
  scoring: 'Count points at the final whistle including overtime. Exclude shootouts and later revisions. Abstain if a final result is unavailable.',
  timing: 'Register before slot 10. Observe from slot 10 until sealed. Seal at or after slot 40.',
  result: 'A higher pays Yes. B higher pays No. An equal score refunds both stakes. Each recovers its wallet reserve.',
  decision: 'One fixed seat per observer. Require four or more matching outcomes with no other qualifying outcome. The proposed outcome must be the only compatible outcome. Otherwise remain pending indefinitely. Governance is advisory.',
  independence: 'A classification is compatible if at most five reported observations disagree with it or one of the three committed groups has no report disagreeing with it. Evaluate Yes, No and tie before sealing, finalizing or releasing funds.',
  evidence: 'Observer wallet, credential and capture key bind the signed score, sample commitment and Proof of Touch enrollment and observation heads.',
  earnedProgram: earnedProgramKey.address,
  records: addresses(earned), boards: addresses(boards),
  seats: observers.map((key, index) => ({ observer: key.address, group: Math.floor(index / 3), jobs: [index % 3, index % 3 + 4] })),
});
export const termsHash = sha(Buffer.from(termsDocument, 'utf8'));
