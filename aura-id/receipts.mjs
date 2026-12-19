import { createHash } from 'node:crypto';
import { canonical, issueTouch, touchDigest, verifyTouch } from './touch.mjs';

const hash = bytes => createHash('sha256').update(bytes).digest('hex');
const leaf = value => hash(canonical(value));
const pair = (left, right) => hash(Buffer.from(left + right, 'hex'));
const digest = value => typeof value === 'string' && /^[a-f0-9]{64}$/.test(value);
const fields = ['registry', 'program', 'genesis', 'seq', 'previous', 'kind', 'timestamp'];

// Keep the public event separate from the three private leaves.
function checkEvent(event) {
  if (!event || !fields.every(field => Object.hasOwn(event, field)) ||
      Object.keys(event).some(field => field !== 'nullifier' && !fields.includes(field))) {
    throw new Error('Expected only public Aura ID event fields.');
  }
}

// The tally is always leaf 3. Both siblings are on its left, nearest first.
const disclosure = (intent, outcome, roster) => [leaf(roster), pair(leaf(intent), leaf(outcome))];
const rootOf = ([roster, left], tally) => pair(left, pair(roster, leaf(tally)));

export function seal({ privateKey, event, intent, outcome, roster, tally }) {
  canonical(event);
  checkEvent(event);
  const path = disclosure(intent, outcome, roster);
  const root = rootOf(path, tally);
  const envelope = issueTouch({ privateKey, event: { ...event, root } });
  return { ...event, root, tally: structuredClone(tally), path, envelope, head: touchDigest(envelope) };
}

export function openReceipt({ publicKey, receipt }) {
  canonical(receipt);
  // The chain transaction signature is attached after signing. The devnet
  // transaction verifier checks it against the registry instruction separately.
  const { root, tally, path, envelope, head, signature, ...event } = receipt;
  checkEvent(event);
  if (!Array.isArray(path) || path.length !== 2 || !path.every(digest) || rootOf(path, tally) !== root) {
    throw new Error('Tally or Merkle path does not match the receipt root.');
  }
  verifyTouch({ publicKey, event: { ...event, root }, envelope });
  if (touchDigest(envelope) !== head) throw new Error('Proof of Touch digest does not match the receipt head.');
  return true;
}

export function recheck({ publicKey, receipt, intent, outcome, roster, tally }) {
  openReceipt({ publicKey, receipt });
  if (rootOf(disclosure(intent, outcome, roster), tally) !== receipt.root) {
    throw new Error('Private records or tally do not match the receipt root.');
  }
  return true;
}
