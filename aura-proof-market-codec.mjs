export const AURA_PROOF_MARKET_SIZE = 432;
const MAX_U64 = (1n << 64n) - 1n;
const VERSION = 3n;
const LIVE = 1n;
const YES = 2n;
const NO = 3n;
const VOID = 4n;
const NO_QUORUM = 5n;
const outcomes = new Map([['yes', YES], ['no', NO], ['void', VOID]]);
const names = new Map([[YES, 'yes'], [NO, 'no'], [VOID, 'void']]);
const labels = new Map([[LIVE, 'funded'], [YES, 'paid-yes'], [NO, 'paid-no'],
  [VOID, 'refunded-void'], [NO_QUORUM, 'refunded-no-quorum']]);
const SYSTEM = '11111111111111111111111111111111';
const LOADER = 'BPFLoaderUpgradeab1e11111111111111111111111';
const PROGRAM_ACCOUNT_SIZE = 36;
const PROGRAM_DATA_HEADER_SIZE = 45;
const MAX_ACCOUNT_SIZE = 10 * 1024 * 1024;
const utf8 = new TextEncoder();
const tag = utf8.encode('AUR3');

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

function isU64(value) {
  return typeof value === 'bigint' && value >= 0n && value <= MAX_U64;
}

function words(...values) {
  const bytes = new Uint8Array(8 * values.length);
  const data = new DataView(bytes.buffer);
  values.forEach((value, i) => data.setBigUint64(i * 8, value, true));
  return bytes;
}

const hex = bytes => Array.from(bytes, byte => byte.toString(16).padStart(2, '0')).join('');
const sha256 = async bytes => new Uint8Array(await crypto.subtle.digest('SHA-256', bytes));
const nonzero = bytes => bytes.length === 32 && bytes.some(byte => byte !== 0);
const fromBase64 = value => Uint8Array.from(atob(value), char => char.charCodeAt(0));

function accountBytes(account, maxSize, message) {
  const data = account?.data;
  requireValue(Array.isArray(data) && data.length === 2 && data[1] === 'base64' && typeof data[0] === 'string' &&
    data[0].length <= 4 * Math.ceil(maxSize / 3), message);
  const bytes = fromBase64(data[0]);
  requireValue(bytes.length <= maxSize, message);
  return bytes;
}

export function hashAuraDocument(document) {
  const bytes = typeof document === 'string' ? utf8.encode(document) : document;
  requireValue(bytes instanceof Uint8Array && bytes.length > 0, 'Provide the exact nonempty document bytes.');
  return sha256(bytes);
}

export async function verifyAuraProgram(sdk, program, getAccount, expectedHash) {
  const account = await getAccount(program);
  requireValue(account?.executable === true, 'The trusted v3 program is unavailable on devnet.');
  if (!expectedHash) return;
  const programError = 'Unexpected Aura program account.';
  requireValue(account.owner === LOADER, programError);
  const stored = accountBytes(account, PROGRAM_ACCOUNT_SIZE, programError);
  requireValue(stored.length === PROGRAM_ACCOUNT_SIZE && new DataView(stored.buffer).getUint32(0, true) === 2, programError);
  const addressEncoder = sdk.getAddressEncoder();
  const [programData] = await sdk.getProgramDerivedAddress({ programAddress: LOADER, seeds: [addressEncoder.encode(program)] });
  requireValue(sdk.getAddressDecoder().decode(stored.subarray(4)) === programData, programError);
  const deployed = await getAccount(programData);
  const dataError = 'Unexpected Aura ProgramData account.';
  requireValue(deployed?.owner === LOADER && deployed.executable === false, dataError);
  const code = accountBytes(deployed, MAX_ACCOUNT_SIZE, dataError);
  const metadata = new DataView(code.buffer);
  requireValue(code.length > PROGRAM_DATA_HEADER_SIZE && metadata.getUint32(0, true) === 3 && code[12] <= 1, dataError);
  requireValue(hex(await sha256(code.subarray(PROGRAM_DATA_HEADER_SIZE))) === expectedHash,
    'The deployed binary differs from the certified Aura build.');
  return { deploymentSlot: metadata.getBigUint64(4, true) };
}

export function findAuraReportQuorum(reports) {
  const groups = new Map();
  for (const { publisher, outcome, evidenceHash } of reports) {
    const id = `${outcome}:${hex(evidenceHash)}`;
    if (!groups.has(id)) groups.set(id, { verdict: outcomes.get(outcome), outcome, evidenceHash, publishers: [] });
    const group = groups.get(id);
    if (!group.publishers.includes(publisher)) group.publishers.push(publisher);
  }
  return [...groups.values()].find(group => group.publishers.length >= 2);
}

export function auraProofPayout({ yesStake, noStake }, outcome) {
  const pot = yesStake + noStake;
  return { yesAmount: outcome === 'yes' ? pot : outcome === 'no' ? 0n : yesStake,
    noAmount: outcome === 'no' ? pot : outcome === 'yes' ? 0n : noStake };
}

export function createAuraProofMarketCodec(sdk) {
  const { AccountRole, address, getAddressEncoder, getAddressDecoder, getProgramDerivedAddress } = sdk;
  const encoder = getAddressEncoder();
  const decoder = getAddressDecoder();
  const writable = address => ({ address, role: AccountRole.WRITABLE });
  const signer = address => ({ address, role: AccountRole.WRITABLE_SIGNER });

  function validatedFields(input) {
    const { acceptBy, cutoff, reportBy, yesStake, noStake } = input;
    requireValue([acceptBy, cutoff, reportBy, yesStake, noStake].every(isU64), 'Use u64 values for slots and stakes.');
    requireValue(acceptBy > 0n && acceptBy <= cutoff && cutoff < reportBy, 'Invalid market deadlines.');
    requireValue(yesStake > 0n && noStake > 0n && yesStake + noStake <= MAX_U64, 'Invalid stakes.');
    const yesWallet = address(input.yesWallet);
    const noWallet = address(input.noWallet);
    requireValue(Array.isArray(input.publishers) && input.publishers.length === 3, 'Use three publishers.');
    const publishers = input.publishers.map(address);
    requireValue(new Set([SYSTEM, yesWallet, noWallet, ...publishers]).size === 6,
      'Use distinct wallets and publishers.');
    return { acceptBy, cutoff, reportBy, yesStake, noStake, yesWallet, noWallet, publishers };
  }

  function encodeOpening(fields, termsHash, nonce) {
    return join(words(1n, fields.acceptBy, fields.cutoff, fields.reportBy, fields.yesStake, fields.noStake),
      termsHash, nonce, ...fields.publishers.map(key => encoder.encode(key)));
  }

  async function derive(program, fields, opening) {
    const digest = await sha256(join(opening, encoder.encode(fields.yesWallet), encoder.encode(fields.noWallet)));
    return getProgramDerivedAddress({ programAddress: program, seeds: [tag, digest] });
  }

  async function prepare(input) {
    const program = address(input.program);
    const fields = validatedFields(input);
    const termsHash = await hashAuraDocument(input.termsDocument);
    for (;;) {
      const nonce = input.nonce === undefined ? crypto.getRandomValues(new Uint8Array(32)) : Uint8Array.from(input.nonce);
      requireValue(nonzero(nonce), 'Use a nonzero 32-byte nonce.');
      const opening = encodeOpening(fields, termsHash, nonce);
      const [market, bump] = await derive(program, fields, opening);
      if (bump === 255) return { program, market, ...fields, termsHash, nonce, opening };
      requireValue(input.nonce === undefined, 'This nonce does not produce the required PDA bump.');
    }
  }

  function fund(market, rentDeposit) {
    requireValue(isU64(rentDeposit) && rentDeposit > 0n, 'Use the quoted rent-exempt balance.');
    return {
      programAddress: market.program,
      accounts: [writable(market.market), signer(market.yesWallet), signer(market.noWallet),
        { address: SYSTEM, role: AccountRole.READONLY }],
      data: join(market.opening, words(rentDeposit)),
    };
  }

  function report(market, publisher, outcome, evidenceHash) {
    const index = market.publishers.indexOf(address(publisher));
    requireValue(index >= 0, 'Use a publisher committed by both wallets.');
    requireValue(outcomes.has(outcome), 'Use yes, no, or void.');
    requireValue(nonzero(evidenceHash), 'Use a nonzero 32-byte evidence hash.');
    return { programAddress: market.program,
      accounts: [writable(market.market), { address: publisher, role: AccountRole.READONLY_SIGNER }],
      data: join(words(2n, BigInt(index), outcomes.get(outcome)), market.termsHash, evidenceHash) };
  }

  function close(market) {
    return { programAddress: market.program,
      accounts: [writable(market.market), writable(market.yesWallet), writable(market.noWallet)], data: words(3n) };
  }

  async function decode(program, market, data) {
    requireValue(data instanceof Uint8Array && data.length === AURA_PROOF_MARKET_SIZE, 'Invalid market size.');
    const view = new DataView(data.buffer, data.byteOffset, data.byteLength);
    const word = offset => view.getBigUint64(offset, true);
    const key = offset => decoder.decode(data.subarray(offset, offset + 32));
    requireValue(word(280) === VERSION, 'Unsupported market schema.');
    const status = word(0);
    requireValue(labels.has(status), 'Unknown market status.');
    const fields = validatedFields({ acceptBy: word(8), cutoff: word(16), reportBy: word(24),
      yesStake: word(32), noStake: word(40), yesWallet: key(56), noWallet: key(88),
      publishers: [key(184), key(216), key(248)] });
    const termsHash = data.slice(120, 152);
    const nonce = data.slice(152, 184);
    requireValue(nonzero(termsHash) && nonzero(nonce), 'Invalid terms commitment or nonce.');
    const [expected, bump] = await derive(address(program), fields, encodeOpening(fields, termsHash, nonce));
    requireValue(expected === address(market) && bump === 255, 'Market address does not commit to these terms.');

    const reports = [];
    for (const [index, publisher] of fields.publishers.entries()) {
      const offset = 288 + index * 48;
      const verdict = word(offset);
      if (verdict === 0n) {
        requireValue(data.subarray(offset + 8, offset + 48).every(byte => byte === 0), 'Uncast report has evidence.');
        continue;
      }
      const outcome = names.get(verdict);
      const slot = word(offset + 8);
      const evidenceHash = data.slice(offset + 16, offset + 48);
      requireValue(outcome && slot >= fields.cutoff && slot < fields.reportBy && nonzero(evidenceHash), 'Invalid publisher report.');
      reports.push({ publisher, outcome, slot, evidenceHash });
    }
    const quorum = findAuraReportQuorum(reports);
    const finalSlot = word(48);
    let payout = null;
    if (status !== LIVE) {
      requireValue(finalSlot >= fields.reportBy && status === (quorum?.verdict ?? NO_QUORUM),
        'Recorded settlement does not match its reports or deadline.');
      payout = auraProofPayout(fields, names.get(status));
    } else {
      requireValue(finalSlot === 0n, 'A funded market cannot carry a settlement slot.');
    }
    return { program, market, ...fields, termsHash, nonce, status: labels.get(status), finalSlot, reports, quorum, payout };
  }

  async function readAccount(program, market, account, observedSlot) {
    const message = 'Expected a finalized account owned by the trusted Aura program.';
    requireValue(account?.owner === address(program) && account.executable === false, message);
    const record = await decode(program, market, accountBytes(account, AURA_PROOF_MARKET_SIZE, message));
    if (observedSlot !== undefined) {
      const slot = Number.isSafeInteger(observedSlot) ? BigInt(observedSlot) : observedSlot;
      requireValue(isU64(slot), 'Invalid Aura account snapshot slot.');
      requireValue(record.finalSlot <= slot && record.reports.every(report => report.slot <= slot),
        'The recorded settlement or report postdates the account snapshot.');
    }
    return record;
  }

  return { prepare, fund, report, close, decode, readAccount };
}
