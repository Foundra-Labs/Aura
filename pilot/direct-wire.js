export const PROGRAM = '2HQMd5zvEng1K4zBj6XAdcjRrUaAXgcm7HLDN9y2Vahi';
export const ANCHOR = 'AHrSGiiiKs976UwhbM4NQynUmAQUcBp67D9zRGUxFTSY';
export const BLOCK_FEED = 'solana-devnet:first-finalized-block-transaction-count:v1';
export const FORMAT = 'foundra-aura/direct-range/v1';
export const CHAIN = 'solana:devnet';
export const SYSTEM = '11111111111111111111111111111111';
export const RECORD_SIZE = 216n;
export const RECEIPT_SIZE = 72n;
const MEMO = 'MemoSq4gqABAXKb96qnH8TysNcWxMyWCqXgDLGmfcHr';
const NOTE_PREFIX = 'foundra-aura/observation/v1:';
const MAX_U64 = (1n << 64n) - 1n;
const utf8 = new TextEncoder();
const decoder = new TextDecoder('utf-8', { fatal: true });
const addressBytes = value => globalThis.solanaWeb3.getAddressEncoder().encode(value);

function requireValue(condition, message) {
  if (!condition) throw new Error(message);
}

export { requireValue, join, words, amount, sha, hex, same };

function join(...parts) {
  const bytes = new Uint8Array(parts.reduce((size, part) => size + part.length, 0));
  let offset = 0;
  for (const part of parts) {
    bytes.set(part, offset);
    offset += part.length;
  }
  return bytes;
}

function words(...values) {
  const bytes = new Uint8Array(values.length * 8);
  const data = new DataView(bytes.buffer);
  values.forEach((value, index) => data.setBigUint64(index * 8, value, true));
  return bytes;
}

const sha = async data => new Uint8Array(await crypto.subtle.digest('SHA-256', data));
const hex = bytes => Array.from(bytes, b => b.toString(16).padStart(2, '0')).join('');
const same = (a, b) => a.length === b.length && a.every((value, index) => value === b[index]);
export const toBase64 = bytes => btoa(String.fromCharCode(...bytes));

function token(data) {
  return toBase64(utf8.encode(JSON.stringify(data))).replaceAll('+', '-').replaceAll('/', '_').replace(/=+$/, '');
}

function untoken(data) {
  requireValue(/^[A-Za-z0-9_-]{1,4000}$/.test(data ?? ''), 'Invalid Aura link.');
  const raw = Uint8Array.from(atob(data.replaceAll('-', '+').replaceAll('_', '/')), ch => ch.charCodeAt(0));
  return JSON.parse(decoder.decode(raw));
}

function amount(value) {
  requireValue(typeof value === 'string' && /^(0|[1-9][0-9]{0,19})$/.test(value) && BigInt(value) <= MAX_U64,
    'Expected a decimal u64 value.');
  return BigInt(value);
}

export function solToLamports(value) {
  requireValue(/^(?:0|[1-9][0-9]{0,8})(?:\.[0-9]{1,9})?$/.test(value), 'Enter a positive test SOL amount with up to nine decimal places.');
  const [whole, fraction = ''] = value.split('.');
  const result = BigInt(whole) * 1_000_000_000n + BigInt(fraction.padEnd(9, '0'));
  requireValue(result > 0n && result <= MAX_U64, 'Stake is outside the supported range.');
  return String(result);
}

export function solText(value) {
  const n = BigInt(value);
  const fraction = String(n % 1_000_000_000n).padStart(9, '0').replace(/0+$/, '');
  return String(n / 1_000_000_000n) + (fraction ? '.' + fraction : '') + ' SOL';
}

function label(value) {
  requireValue(typeof value === 'string' && value.length > 0 && value.trim() === value &&
    !/\p{Cc}/u.test(value) && utf8.encode(value).length <= 160, 'Invalid observation label.');
  return value;
}

export function makeInvite(input) {
  return 'aura:direct#' + token(input);
}

async function observationHash(observation, cutoff) {
  return sha(utf8.encode(JSON.stringify(['foundra-aura/range-observation/v1',
    label(observation.feed), label(observation.unit), String(cutoff)])));
}

export async function reviewInvite(link) {
  const sdk = globalThis.solanaWeb3;
  requireValue(typeof link === 'string' && link.startsWith('aura:direct#'), 'Use an Aura challenge invitation.');
  const terms = untoken(link.slice('aura:direct#'.length));
  requireValue(terms.format === FORMAT && terms.cluster === 'devnet' && terms.program === PROGRAM &&
    terms.anchorProgram === ANCHOR, 'This invite uses a different devnet deployment.');
  const { record, yesWallet, noWallet, observation, sources } = terms;
  requireValue(Array.isArray(sources) && sources.length === 3, 'Three evidence sources are required.');
  const keys = [PROGRAM, ANCHOR, SYSTEM, record, yesWallet, noWallet,
    ...sources.flatMap(source => [source.publisher, source.receipt])].map(value => sdk.address(value));
  requireValue(new Set(keys).size === keys.length, 'Use distinct wallet, program, and receipt addresses.');
  const acceptBy = amount(terms.acceptBy);
  const cutoff = amount(terms.cutoff);
  const resolveBy = amount(terms.resolveBy);
  const yesStake = amount(terms.yesStakeLamports);
  const noStake = amount(terms.noStakeLamports);
  requireValue(acceptBy > 0n && acceptBy <= cutoff && cutoff < resolveBy, 'The challenge deadlines are out of order.');
  requireValue(yesStake > 0n && noStake > 0n && yesStake + noStake <= MAX_U64, 'Invalid stakes.');
  const strike = amount(terms.strike);
  const observationId = await observationHash(observation, cutoff);
  const rule = join(addressBytes(ANCHOR), observationId, words(strike), ...sources.flatMap(source =>
    [addressBytes(source.publisher), addressBytes(source.receipt)]));
  const openData = join(words(1n, acceptBy, cutoff, resolveBy, yesStake, noStake), rule);
  const challengeHash = hex(await sha(join(openData, ...[PROGRAM, record, yesWallet, noWallet].map(addressBytes))));
  return { link, terms, openData, challengeHash, observationId: hex(observationId), ruleDigest: hex(await sha(rule)) };
}

export function shareUrl(current, link, approval) {
  const url = new URL('/direct/', current);
  url.hash = new URLSearchParams({ invite: link.split('#')[1], ...(approval && { approval: token(approval) }) }).toString();
  return url.toString();
}

export function recordUrl(current, record, opening, path = '/direct/') {
  const url = new URL(path, current);
  url.hash = new URLSearchParams({ record, ...(opening && { opening }) }).toString();
  return url.toString();
}

export function readShare(input) {
  const sdk = globalThis.solanaWeb3;
  const text = input.trim();
  if (text.startsWith('aura:direct#')) return { link: text };
  if (/^[1-9A-HJ-NP-Za-km-z]{32,44}$/.test(text)) return { record: sdk.address(text) };
  let url;
  try {
    url = new URL(text);
  } catch {
    throw new Error('Paste a complete Aura invitation link.');
  }
  const raw = url.hash.slice(1);
  requireValue(raw.length <= 8500, 'Aura link is too large.');
  const data = new URLSearchParams(raw);
  if (data.has('record')) return { record: sdk.address(data.get('record')),
    opening: data.has('opening') ? sdk.signature(data.get('opening')) : undefined };
  requireValue(data.has('invite'), 'The link does not contain an Aura invitation.');
  return { link: 'aura:direct#' + data.get('invite'),
    approval: data.has('approval') ? untoken(data.get('approval')) : null };
}

export function readPublisherPair(input) {
  let value;
  try {
    value = JSON.parse(input);
  } catch {
    throw new Error('Paste the publisher pair copied from the publisher desk.');
  }
  requireValue(value && typeof value.publisher === 'string' && typeof value.receipt === 'string',
    'A publisher pair needs a wallet address and a receipt address.');
  const { publisher, receipt } = value;
  const address = globalThis.solanaWeb3.address;
  const pair = { publisher: address(publisher), receipt: address(receipt) };
  requireValue(pair.publisher !== pair.receipt, 'Use a separate unused receipt address.');
  return pair;
}

export function compileFunding(challenge, quote) {
  const sdk = globalThis.solanaWeb3;
  requireValue(quote?.challengeHash === challenge.challengeHash, 'The funding quote belongs to a different challenge.');
  const { record, yesWallet, noWallet, sources } = challenge.terms;
  const rent = amount(quote.rentLamports);
  const lastValidBlockHeight = amount(quote.lastValidBlockHeight);
  requireValue(rent > 0n && lastValidBlockHeight > 0n, 'Invalid devnet funding quote.');
  const meta = (key, role = sdk.AccountRole.WRITABLE_SIGNER) => ({ address: sdk.address(key), role });
  const readonly = key => meta(key, sdk.AccountRole.READONLY);
  const instructions = [
    { programAddress: SYSTEM, accounts: [meta(yesWallet), meta(record)],
      data: join(new Uint8Array(4), words(rent, RECORD_SIZE), addressBytes(PROGRAM)) },
    { programAddress: PROGRAM, accounts: [meta(record), meta(yesWallet), meta(noWallet), readonly(SYSTEM),
      ...sources.map(source => readonly(source.receipt))], data: challenge.openData },
  ];
  if (quote.observationNote === true) {
    const { feed, unit } = challenge.terms.observation;
    instructions.push({ programAddress: MEMO, accounts: [],
      data: utf8.encode(NOTE_PREFIX + JSON.stringify([feed, unit])) });
  }
  const message = sdk.pipe(sdk.createTransactionMessage({ version: 0 }),
    value => sdk.setTransactionMessageFeePayer(yesWallet, value),
    value => sdk.setTransactionMessageLifetimeUsingBlockhash({ blockhash: sdk.blockhash(quote.blockhash), lastValidBlockHeight }, value),
    value => sdk.appendTransactionMessageInstructions(instructions, value));
  const transaction = sdk.compileTransaction(message);
  requireValue(sdk.getTransactionEncoder().encode(transaction).length <= 1232, 'The funding transaction exceeds Solana’s packet limit.');
  return transaction;
}

export function decodeRecord(bytes) {
  requireValue(bytes.length === Number(RECORD_SIZE), 'Unexpected Aura account size.');
  const data = new DataView(bytes.buffer, bytes.byteOffset, bytes.byteLength);
  const word = offset => data.getBigUint64(offset, true);
  const state = ['', 'funded', 'paid-yes', 'paid-no', 'refunded-inconclusive', 'refunded-expired'][Number(word(0))];
  requireValue(state, 'Invalid Aura account state.');
  const addresses = globalThis.solanaWeb3.getAddressDecoder();
  const key = offset => addresses.decode(bytes.subarray(offset, offset + 32));
  return { state, acceptBy: String(word(8)), cutoff: String(word(16)), resolveBy: String(word(24)),
    yesStakeLamports: String(word(32)), noStakeLamports: String(word(40)), finalSlot: String(word(48)),
    yesWallet: key(56), noWallet: key(88), ruleDigest: hex(bytes.subarray(120, 152)),
    challengeHash: hex(bytes.subarray(152, 184)), anchorProgram: key(184) };
}

export async function readOpening(record, tx, state) {
  const sdk = globalThis.solanaWeb3;
  requireValue(tx?.meta?.err === null, 'A successful finalized opening transaction is required.');
  const message = tx.transaction.message;
  const keys = message.accountKeys;
  const signers = new Set(keys.slice(0, message.header.numRequiredSignatures));
  requireValue([record, state.yesWallet, state.noWallet].every(key => signers.has(key)), 'The opening lacks a required wallet signature.');
  const base58 = sdk.getBase58Encoder();
  const instructions = message.instructions.filter(ix => keys[ix.programIdIndex] === PROGRAM)
    .map(ix => ({ accounts: ix.accounts.map(index => keys[index]), bytes: base58.encode(ix.data) }))
    .filter(({ accounts, bytes }) => accounts[0] === record && bytes.length === 312 &&
      new DataView(bytes.buffer, bytes.byteOffset, bytes.byteLength).getBigUint64(0, true) === 1n);
  requireValue(instructions.length === 1, 'The transaction has no unique Aura opening for this account.');
  const { accounts, bytes } = instructions[0];
  const data = new DataView(bytes.buffer, bytes.byteOffset, bytes.byteLength);
  const word = offset => String(data.getBigUint64(offset, true));
  const addresses = sdk.getAddressDecoder();
  const key = offset => addresses.decode(bytes.subarray(offset, offset + 32));
  const sources = [120, 184, 248].map(offset => ({ publisher: key(offset), receipt: key(offset + 32) }));
  const expected = [record, state.yesWallet, state.noWallet, SYSTEM, ...sources.map(source => source.receipt)];
  requireValue(accounts.length === expected.length && expected.every((key, i) => accounts[i] === key),
    'The opening accounts do not match the committed roles.');
  const values = [state.acceptBy, state.cutoff, state.resolveBy, state.yesStakeLamports, state.noStakeLamports];
  requireValue(values.every((value, i) => word(8 + i * 8) === value) && BigInt(tx.slot) < BigInt(state.acceptBy),
    'The opening values do not match the finalized record.');
  const challengeHash = hex(await sha(join(bytes, ...[PROGRAM, record, state.yesWallet, state.noWallet].map(addressBytes))));
  const ruleDigest = hex(await sha(bytes.subarray(48)));
  requireValue(challengeHash === state.challengeHash && ruleDigest === state.ruleDigest && key(48) === ANCHOR &&
    state.anchorProgram === ANCHOR, 'The on-chain opening does not match the finalized commitments.');
  const observationId = bytes.subarray(80, 112);
  let observation = null;
  for (const ix of message.instructions.filter(ix => keys[ix.programIdIndex] === MEMO)) {
    try {
      const note = decoder.decode(base58.encode(ix.data));
      if (!note.startsWith(NOTE_PREFIX)) continue;
      const [feed, unit] = JSON.parse(note.slice(NOTE_PREFIX.length));
      if (same(await observationHash({ feed, unit }, state.cutoff), observationId)) {
        observation = { feed, unit };
        break;
      }
    } catch {
      continue;
    }
  }
  const terms = { format: FORMAT, cluster: 'devnet', program: PROGRAM, anchorProgram: ANCHOR, record,
    yesWallet: state.yesWallet, noWallet: state.noWallet, acceptBy: state.acceptBy, cutoff: state.cutoff,
    resolveBy: state.resolveBy, yesStakeLamports: state.yesStakeLamports, noStakeLamports: state.noStakeLamports,
    observation, strike: word(112), sources };
  return { terms, openData: bytes, challengeHash, ruleDigest, observationId: hex(observationId),
    opening: tx.transaction.signatures[0], link: observation ? makeInvite(terms) : null };
}

export function compileTerminal(challenge, payer, lifetime, count = null) {
  const sdk = globalThis.solanaWeb3;
  const { record, yesWallet, noWallet, sources } = challenge.terms;
  const write = address => ({ address, role: sdk.AccountRole.WRITABLE });
  const read = address => ({ address, role: sdk.AccountRole.READONLY });
  const instruction = { programAddress: PROGRAM,
    accounts: [write(record), ...(count === null ? [] : sources.map(source => read(source.receipt))),
      write(yesWallet), write(noWallet)],
    data: count === null ? words(3n) : join(words(2n), challenge.openData.subarray(48),
      words(count, count, count, count, count, count)),
  };
  return sdk.compileTransaction(sdk.pipe(sdk.createTransactionMessage({ version: 0 }),
    value => sdk.setTransactionMessageFeePayer(sdk.address(payer), value),
    value => sdk.setTransactionMessageLifetimeUsingBlockhash(lifetime, value),
    value => sdk.appendTransactionMessageInstructions([instruction], value)));
}

export function observationReceiptDigest(challenge, count) {
  return sha(join(utf8.encode('AURARNG1'), challenge.openData.subarray(80, 112), words(count, count)));
}

export function compileReceiptPublication(publisher, receipt, digest, topUp, existing, lifetime) {
  const sdk = globalThis.solanaWeb3;
  requireValue(digest.length === 32, 'Expected a receipt digest.');
  const meta = (address, role) => ({ address: sdk.address(address), role });
  const payer = meta(publisher, sdk.AccountRole.WRITABLE_SIGNER);
  const key = meta(receipt, sdk.AccountRole.WRITABLE_SIGNER);
  const system = (discriminator, accounts, data) => ({ programAddress: SYSTEM, accounts,
    data: join(Uint8Array.of(discriminator, 0, 0, 0), data) });
  const funding = existing ? [
    ...(topUp ? [system(2, [payer, meta(receipt, sdk.AccountRole.WRITABLE)], words(topUp))] : []),
    system(8, [key], words(RECEIPT_SIZE)), system(1, [key], addressBytes(ANCHOR)),
  ] : [system(0, [payer, key], join(words(topUp, RECEIPT_SIZE), addressBytes(ANCHOR)))];
  const publish = { programAddress: ANCHOR,
    accounts: [key, meta(publisher, sdk.AccountRole.READONLY_SIGNER)], data: digest };
  return sdk.compileTransaction(sdk.pipe(sdk.createTransactionMessage({ version: 0 }),
    value => sdk.setTransactionMessageFeePayer(publisher, value),
    value => sdk.setTransactionMessageLifetimeUsingBlockhash(lifetime, value),
    value => sdk.appendTransactionMessageInstructions([...funding, publish], value)));
}

export async function newRecord() {
  const keypair = await crypto.subtle.generateKey('Ed25519', false, ['sign', 'verify']);
  const publicKey = new Uint8Array(await crypto.subtle.exportKey('raw', keypair.publicKey));
  return { address: globalThis.solanaWeb3.getAddressDecoder().decode(publicKey), key: keypair.privateKey };
}

export async function requireSignature(tx, signer, bytes, signerSdk = globalThis.solanaWeb3) {
  requireValue(bytes?.length === 64 && await signerSdk.verifySignature(await signerSdk.getPublicKeyFromAddress(signer), bytes, tx.messageBytes),
    'Invalid approval for the reviewed transaction.');
}

export async function makeApproval(challenge, quote, record, sign) {
  const { yesWallet } = challenge.terms;
  requireValue(record?.address === challenge.terms.record, 'Open the original browser to sign or renew this invitation.');
  const tx = compileFunding(challenge, quote);
  const recordSignature = new Uint8Array(await crypto.subtle.sign('Ed25519', record.key, tx.messageBytes));
  const partial = { ...tx, signatures: { ...tx.signatures, [record.address]: recordSignature } };
  await requireSignature(partial, record.address, recordSignature);
  const approval = await sign(partial, yesWallet);
  return { quote, transaction: globalThis.solanaWeb3.getBase64EncodedWireTransaction(approval) };
}

export async function openApproval(challenge, envelope) {
  const expected = compileFunding(challenge, envelope?.quote);
  requireValue(typeof envelope.transaction === 'string' && envelope.transaction.length <= 1644, 'Invalid funding approval.');
  const bytes = Uint8Array.from(atob(envelope.transaction), ch => ch.charCodeAt(0));
  const approved = globalThis.solanaWeb3.getTransactionDecoder().decode(bytes);
  const { record, yesWallet, noWallet } = challenge.terms;
  requireValue(same(approved.messageBytes, expected.messageBytes) && approved.signatures[noWallet] === null,
    'Funding changes the reviewed terms or already includes the No wallet.');
  await requireSignature(approved, record, approved.signatures[record]);
  await requireSignature(approved, yesWallet, approved.signatures[yesWallet]);
  return approved;
}

export async function signInWallet(wallet, account, tx, signer) {
  const sdk = globalThis.solanaWeb3;
  requireValue(account?.address === signer, 'Connect the wallet named on this side of the invitation.');
  requireValue(account.chains?.includes(CHAIN), 'Enable Solana devnet in this wallet and reconnect.');
  const feature = wallet.features['solana:signTransaction'];
  requireValue(feature?.supportedTransactionVersions?.includes(0), 'This wallet needs support for Solana versioned transactions.');
  const bytes = Uint8Array.from(atob(sdk.getBase64EncodedWireTransaction(tx)), ch => ch.charCodeAt(0));
  const [output] = await feature.signTransaction({ account, chain: CHAIN, transaction: bytes });
  requireValue(output?.signedTransaction, 'The wallet did not return a signed transaction.');
  const signed = sdk.getTransactionDecoder().decode(output.signedTransaction);
  requireValue(same(signed.messageBytes, tx.messageBytes), 'The wallet changed the reviewed transaction.');
  await requireSignature(tx, signer, signed.signatures[signer]);
  return { ...tx, signatures: { ...tx.signatures, [signer]: signed.signatures[signer] } };
}

export function serializeFunding(tx) {
  const sdk = globalThis.solanaWeb3;
  return { transaction: sdk.getBase64EncodedWireTransaction(tx), signature: sdk.getSignatureFromTransaction(tx) };
}
