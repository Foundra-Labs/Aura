export const AURA_RECORD_SIZE = 480;
const VERSION = 2n;
const FEED = 1n;
const OBSERVATION_SPAN = 63n;
const MAX_U64 = (1n << 64n) - 1n;
const SYSTEM_PROGRAM = '11111111111111111111111111111111';
const utf8 = new TextEncoder();
const tag = utf8.encode('AUR2');
const observationTag = utf8.encode('AURBLK2\0');
const receiptTag = utf8.encode('AURARNG1');
const statuses = ['', 'funded', 'paid-yes', 'paid-no', 'refunded-inconclusive', 'refunded-expired'];

function requireValue(condition, message) {
  if (!condition) throw new Error(message);
}

function join(...parts) {
  const result = new Uint8Array(parts.reduce((length, part) => length + part.length, 0));
  let offset = 0;
  for (const part of parts) {
    result.set(part, offset);
    offset += part.length;
  }
  return result;
}

function words(...values) {
  const bytes = new Uint8Array(values.length * 8);
  const view = new DataView(bytes.buffer);
  values.forEach((value, i) => view.setBigUint64(i * 8, value, true));
  return bytes;
}

const sha256 = async bytes => new Uint8Array(await crypto.subtle.digest('SHA-256', bytes));
const same = (left, right) => left.length === right.length && left.every((value, i) => value === right[i]);
const fromBase64 = value => Uint8Array.from(atob(value), char => char.charCodeAt(0));

function replay(terms, bounds) {
  requireValue(bounds.every(([lower, upper]) => lower <= upper), 'Invalid report bounds.');
  const { yesStake, noStake, rule } = terms;
  const median = index => bounds.map(pair => pair[index]).sort((a, b) => a < b ? -1 : a > b ? 1 : 0)[1];
  if (rule.strike < median(0)) return { status: 'paid-yes', yesAmount: yesStake + noStake, noAmount: 0n };
  if (median(1) <= rule.strike) return { status: 'paid-no', yesAmount: 0n, noAmount: yesStake + noStake };
  return { status: 'refunded-inconclusive', yesAmount: yesStake, noAmount: noStake };
}

export function createAuraRecordCodec(sdk) {
  const { address, getAddressDecoder, getProgramDerivedAddress } = sdk;
  const decoder = getAddressDecoder();

  async function decodeAuraRecord(program, record, bytes) {
    requireValue(bytes instanceof Uint8Array && bytes.byteLength === AURA_RECORD_SIZE, 'Unexpected Aura account size.');
    const view = new DataView(bytes.buffer, bytes.byteOffset, bytes.byteLength);
    const word = offset => view.getBigUint64(offset, true);
    const key = offset => decoder.decode(bytes.subarray(offset, offset + 32));
    requireValue(word(472) === VERSION, 'Unknown Aura record version.');
    requireValue(word(416) === FEED, 'Unknown Aura evidence feed.');
    const status = statuses[Number(word(0))];
    requireValue(status, 'Unknown Aura record status.');

    const yesWallet = key(56);
    const noWallet = key(88);
    const acceptBy = word(8);
    const cutoff = word(16);
    const resolveBy = word(24);
    const yesStake = word(32);
    const noStake = word(40);
    const anchorProgram = key(120);
    const observationId = bytes.slice(152, 184);
    const sources = [192, 256, 320].map(offset => ({ publisher: key(offset), receipt: key(offset + 32) }));
    requireValue(acceptBy > 0n && acceptBy <= cutoff && cutoff + OBSERVATION_SPAN < resolveBy, 'Invalid challenge deadlines.');
    requireValue(yesStake > 0n && noStake > 0n && yesStake + noStake <= MAX_U64, 'Invalid challenge stakes.');
    requireValue(anchorProgram !== SYSTEM_PROGRAM, 'Invalid Receipt Anchor program.');
    const accounts = [record, yesWallet, noWallet, SYSTEM_PROGRAM, ...sources.map(source => source.receipt)];
    const publishers = sources.map(source => source.publisher);
    requireValue(new Set(accounts).size === accounts.length, 'Invalid participant or receipt accounts.');
    requireValue(new Set(publishers).size === publishers.length && !publishers.includes(yesWallet) && !publishers.includes(noWallet),
      'Invalid committed publishers.');
    requireValue(same(observationId, await sha256(join(observationTag, bytes.subarray(16, 24)))), 'Invalid observation commitment.');
    requireValue(bytes.subarray(384, 416).some(byte => byte !== 0), 'Invalid zero nonce.');

    const opening = join(words(1n), bytes.subarray(8, 48), bytes.subarray(120, 424));
    const digest = await sha256(join(opening, bytes.subarray(56, 120)));
    const [derived, bump] = await getProgramDerivedAddress({ programAddress: address(program), seeds: [tag, digest] });
    requireValue(bump === 255 && derived === address(record), 'The account address does not commit to these terms.');
    const terms = { acceptBy, cutoff, resolveBy, yesStake, noStake,
      rule: { anchorProgram, observationId: Uint8Array.from(observationId), strike: word(184), sources } };

    const finalSlot = word(48);
    const bounds = [424, 440, 456].map(offset => [word(offset), word(offset + 8)]);
    const funded = status === 'funded';
    const expired = status === 'refunded-expired';
    let payout = null;
    if (funded || expired) {
      requireValue(bounds.flat().every(value => value === 0n), 'Unexpected evidence in an unsettled or expired record.');
    }
    if (funded) {
      requireValue(finalSlot === 0n, 'A funded record should have no final slot.');
    } else {
      requireValue(expired ? finalSlot >= resolveBy : finalSlot >= cutoff + OBSERVATION_SPAN && finalSlot < resolveBy,
        'The record closed outside the applicable window.');
      const result = expired ? { status: 'refunded-expired', yesAmount: yesStake, noAmount: noStake } : replay(terms, bounds);
      requireValue(result.status === status, 'The recorded result differs from the evidence replay.');
      payout = { ...result, yesWallet, noWallet };
    }
    return { version: VERSION, feed: 'first-finalized-block-transaction-count', program, record, yesWallet, noWallet,
      status, finalSlot, terms, bounds: funded || expired ? null : bounds, payout };
  }

  function readAuraAccount(program, record, account) {
    requireValue(account && !account.executable && account.owner === address(program),
      'This address is not an account owned by the trusted Aura program.');
    requireValue(account.data?.[1] === 'base64' && account.data[0]?.length === AURA_RECORD_SIZE / 3 * 4,
      'Unexpected Aura account data.');
    return decodeAuraRecord(program, record, fromBase64(account.data[0]));
  }

  async function checkAuraReceipt(challenge, index, account) {
    const { anchorProgram, observationId, sources } = challenge.terms.rule;
    if (!account) return 'missing';
    if (account.executable || account.owner !== anchorProgram || account.data?.[1] !== 'base64' ||
        account.data[0]?.length !== 96) return 'mismatch';
    const bytes = fromBase64(account.data[0]);
    if (bytes.length !== 72) return 'mismatch';
    const version = new DataView(bytes.buffer).getBigUint64(0, true);
    if (version !== 1n || decoder.decode(bytes.subarray(8, 40)) !== sources[index].publisher) return 'mismatch';
    const bounds = challenge.bounds?.[index];
    if (!bounds) return 'present';
    const expected = await sha256(join(receiptTag, observationId, words(...bounds)));
    return same(bytes.subarray(40, 72), expected) ? 'verified' : 'mismatch';
  }

  return { decodeAuraRecord, readAuraAccount, checkAuraReceipt };
}
