export const AURA_PROOF_MARKET_SIZE = 432;
export const AURA_CHALLENGE_MARKET_SIZE = 928;
export const AURA_INDEPENDENT_MARKET_SIZE = 952;
const MAX_U64 = (1n << 64n) - 1n;
const LIVE = 1n;
const YES = 2n;
const NO = 3n;
const VOID = 4n;
const NO_QUORUM = 5n;
const UNRESOLVED_DISPUTE = 6n;
const outcomes = new Map([['yes', YES], ['no', NO], ['void', VOID]]);
const names = new Map([[YES, 'yes'], [NO, 'no'], [VOID, 'void']]);
const labels = new Map([[LIVE, 'funded'], [YES, 'paid-yes'], [NO, 'paid-no'],
  [VOID, 'refunded-void'], [NO_QUORUM, 'refunded-no-quorum'], [UNRESOLVED_DISPUTE, 'refunded-dispute']]);
const SYSTEM = '11111111111111111111111111111111';
const LOADER = 'BPFLoaderUpgradeab1e11111111111111111111111';
const PROGRAM_ACCOUNT_SIZE = 36;
const PROGRAM_DATA_HEADER_SIZE = 45;
const MAX_ACCOUNT_SIZE = 10 * 1024 * 1024;
const utf8 = new TextEncoder();
const legacyTag = utf8.encode('AUR3');
const challengeTag = utf8.encode('AUR4');
const independentTag = utf8.encode('AUR5');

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
const nonzero = bytes => bytes instanceof Uint8Array && bytes.length === 32 && bytes.some(byte => byte !== 0);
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
  requireValue(account?.executable === true, 'The trusted Aura program is unavailable on devnet.');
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

// The public challenge cannot consume either party's reserved slot.
function challengeIndex(fields, challenger) {
  requireValue(challenger !== SYSTEM, 'Use a nonzero challenger address.');
  return challenger === fields.yesWallet ? 0 : challenger === fields.noWallet ? 1 : 2;
}

function sameEvidence(a, b) {
  return a.outcome === b.outcome && hex(a.evidenceHash) === hex(b.evidenceHash);
}

function requireAlternative(proposal, challenge) {
  requireValue(proposal, 'A challenge requires a proposed settlement.');
  requireValue(!sameEvidence(proposal, challenge), 'Challenge with a different outcome or evidence hash.');
}

function requireCandidate(proposal, challenges, review) {
  requireValue(proposal && challenges.length > 0, 'A review requires a challenged proposal.');
  requireValue([proposal, ...challenges].some(candidate => sameEvidence(candidate, review)),
    'Review the exact outcome and evidence hash of the proposal or a challenge.');
}

export function createAuraProofMarketCodec(sdk) {
  return marketCodec(sdk, false);
}

// V5 has distinct funding terms, a market-only finalization and two separate
// releases. Legacy clients cannot opt into these operations by changing a field.
export function createAuraIndependentMarketCodec(sdk) {
  return marketCodec(sdk, true);
}

function marketCodec(sdk, independent) {
  const { AccountRole, address, getAddressEncoder, getAddressDecoder, getProgramDerivedAddress } = sdk;
  const encoder = getAddressEncoder();
  const decoder = getAddressDecoder();
  const writable = address => ({ address, role: AccountRole.WRITABLE });
  const signer = address => ({ address, role: AccountRole.WRITABLE_SIGNER });

  function validatedFields(input) {
    const { acceptBy, cutoff, reportBy, yesStake, noStake } = input;
    requireValue(independent === (input.walletReserve !== undefined), 'Wrong market version for this wallet reserve.');
    requireValue([acceptBy, cutoff, reportBy, yesStake, noStake].every(isU64), 'Use u64 values for slots and stakes.');
    requireValue(acceptBy > 0n && acceptBy <= cutoff && cutoff < reportBy, 'Invalid market deadlines.');
    requireValue(yesStake > 0n && noStake > 0n && yesStake + noStake <= MAX_U64, 'Invalid stakes.');
    const yesWallet = address(input.yesWallet);
    const noWallet = address(input.noWallet);
    requireValue(Array.isArray(input.publishers) && input.publishers.length === 3, 'Use three publishers.');
    const publishers = input.publishers.map(address);
    requireValue(new Set([SYSTEM, yesWallet, noWallet, ...publishers]).size === 6,
      'Use distinct wallets and publishers.');
    const fields = { acceptBy, cutoff, reportBy, yesStake, noStake, yesWallet, noWallet, publishers };
    const { challengeBy, resolveBy } = input;
    if (!independent && input.reviewers === undefined && challengeBy === undefined && resolveBy === undefined) return fields;
    requireValue(isU64(challengeBy) && isU64(resolveBy) && reportBy < challengeBy && challengeBy < resolveBy,
      'Invalid challenge or resolution deadlines.');
    requireValue(Array.isArray(input.reviewers) && input.reviewers.length === 3, 'Use three reviewers.');
    const reviewers = input.reviewers.map(address);
    requireValue(new Set([SYSTEM, yesWallet, noWallet, ...publishers, ...reviewers]).size === 9,
      'Use distinct wallets, publishers and reviewers.');
    const challenge = { ...fields, challengeBy, resolveBy, reviewers };
    if (!independent) return challenge;
    const { walletReserve } = input;
    requireValue(isU64(walletReserve) && walletReserve > 0n && yesStake + noStake + 2n * walletReserve <= MAX_U64,
      'Invalid wallet reserve or overflowing escrow.');
    return { ...challenge, walletReserve };
  }

  function encodeOpening(fields, termsHash, nonce) {
    const base = join(words(1n, fields.acceptBy, fields.cutoff, fields.reportBy, fields.yesStake, fields.noStake),
      termsHash, nonce, ...fields.publishers.map(key => encoder.encode(key)));
    if (!fields.reviewers) return base;
    const challenged = join(base, words(fields.challengeBy, fields.resolveBy),
      ...fields.reviewers.map(key => encoder.encode(key)));
    return independent ? join(challenged, words(fields.walletReserve)) : challenged;
  }

  async function derive(program, fields, opening) {
    const digest = await sha256(join(opening, encoder.encode(fields.yesWallet), encoder.encode(fields.noWallet)));
    const tag = independent ? independentTag : fields.reviewers ? challengeTag : legacyTag;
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
    if (independent) {
      const fields = validatedFields(market);
      const opening = encodeOpening(fields, market.termsHash, market.nonce);
      requireValue(opening.length === 328 && market.opening?.length === opening.length &&
        opening.every((byte, index) => byte === market.opening[index]), 'The signed market terms have changed.');
      // Both rent quotes must use the same rate and 128-byte storage overhead.
      requireValue(rentDeposit * 128n === fields.walletReserve * BigInt(AURA_INDEPENDENT_MARKET_SIZE + 128) &&
        rentDeposit + fields.yesStake + fields.noStake + 2n * fields.walletReserve <= MAX_U64,
        'Inconsistent record rent and wallet reserve or overflowing escrow.');
    } else {
      requireValue(market.walletReserve === undefined && market.opening.length === (market.reviewers ? 320 : 208),
        'Use the matching market version for funding.');
    }
    return {
      programAddress: market.program,
      accounts: [writable(market.market), signer(market.yesWallet), signer(market.noWallet),
        { address: SYSTEM, role: AccountRole.READONLY }],
      data: join(market.opening, words(rentDeposit)),
    };
  }

  function evidenceInstruction(market, op, signer, index, outcome, evidenceHash) {
    requireValue(outcomes.has(outcome), 'Use yes, no, or void.');
    requireValue(nonzero(evidenceHash), 'Use a nonzero 32-byte evidence hash.');
    return { programAddress: market.program,
      accounts: [writable(market.market), { address: signer, role: AccountRole.READONLY_SIGNER }],
      data: join(words(op, BigInt(index), outcomes.get(outcome)), market.termsHash, evidenceHash) };
  }

  function report(market, publisher, outcome, evidenceHash) {
    const index = market.publishers.indexOf(address(publisher));
    requireValue(index >= 0, 'Use a publisher committed by both wallets.');
    return evidenceInstruction(market, 2n, publisher, index, outcome, evidenceHash);
  }

  function challenge(market, challenger, outcome, evidenceHash) {
    requireValue(market.reviewers, 'This market does not support evidence challenges.');
    const index = challengeIndex(market, address(challenger));
    const instruction = evidenceInstruction(market, 4n, challenger, index, outcome, evidenceHash);
    if (market.challenges) {
      requireAlternative(market.proposal, { outcome, evidenceHash });
      requireValue(!market.challenges.some(item => challengeIndex(market, item.challenger) === index),
        'This challenge slot is already occupied.');
    }
    return instruction;
  }

  function review(market, reviewer, outcome, evidenceHash) {
    requireValue(market.reviewers, 'This market does not support evidence reviews.');
    const index = market.reviewers.indexOf(address(reviewer));
    requireValue(index >= 0, 'Use a reviewer committed by both wallets.');
    const instruction = evidenceInstruction(market, 5n, reviewer, index, outcome, evidenceHash);
    if (market.reviews) {
      requireCandidate(market.proposal, market.challenges, { outcome, evidenceHash });
      requireValue(!market.reviews.some(item => item.publisher === reviewer), 'Your review is already on chain.');
    }
    return instruction;
  }

  function close(market) {
    requireValue(market.walletReserve === undefined && market.opening?.length !== 328,
      'Use independent finalization and release for a V5 market.');
    return { programAddress: market.program,
      accounts: [writable(market.market), writable(market.yesWallet), writable(market.noWallet)], data: words(3n) };
  }

  function finalize(market) {
    requireValue(isU64(market.walletReserve) && market.walletReserve > 0n, 'Expected a V5 market.');
    return { programAddress: market.program, accounts: [writable(market.market)], data: words(3n) };
  }

  function release(market, side) {
    requireValue(isU64(market.walletReserve) && market.walletReserve > 0n, 'Expected a V5 market.');
    requireValue(side === 'yes' || side === 'no', 'Select the yes or no wallet.');
    const yes = side === 'yes';
    return { programAddress: market.program,
      accounts: [writable(market.market), writable(yes ? market.yesWallet : market.noWallet)],
      data: words(6n, yes ? 0n : 1n) };
  }

  async function decode(program, market, data) {
    const sizes = independent ? [AURA_INDEPENDENT_MARKET_SIZE] : [AURA_PROOF_MARKET_SIZE, AURA_CHALLENGE_MARKET_SIZE];
    requireValue(data instanceof Uint8Array && sizes.includes(data.length), 'Invalid market size.');
    const withReviews = data.length !== AURA_PROOF_MARKET_SIZE;
    const view = new DataView(data.buffer, data.byteOffset, data.byteLength);
    const word = offset => view.getBigUint64(offset, true);
    const key = offset => decoder.decode(data.subarray(offset, offset + 32));
    requireValue(word(280) === (independent ? 5n : withReviews ? 4n : 3n), 'Unsupported market schema.');
    const status = word(0);
    requireValue(labels.has(status) && (withReviews || status !== UNRESOLVED_DISPUTE), 'Unknown market status.');
    const fields = validatedFields({ acceptBy: word(8), cutoff: word(16), reportBy: word(24),
      yesStake: word(32), noStake: word(40), yesWallet: key(56), noWallet: key(88),
      publishers: [key(184), key(216), key(248)],
      ...(withReviews && { challengeBy: word(432), resolveBy: word(440), reviewers: [key(448), key(480), key(512)] }),
      ...(independent && { walletReserve: word(928) }) });
    const termsHash = data.slice(120, 152);
    const nonce = data.slice(152, 184);
    requireValue(nonzero(termsHash) && nonzero(nonce), 'Invalid terms commitment or nonce.');
    const [expected, bump] = await derive(address(program), fields, encodeOpening(fields, termsHash, nonce));
    requireValue(expected === address(market) && bump === 255, 'Market address does not commit to these terms.');

    function evidenceAt(offset, size, start, end) {
      const verdict = word(offset);
      if (verdict === 0n) {
        requireValue(data.subarray(offset + 8, offset + size).every(byte => byte === 0), 'Uncast report has evidence.');
        return null;
      }
      const outcome = names.get(verdict);
      const slot = word(offset + 8);
      const evidenceHash = data.slice(offset + 16, offset + 48);
      requireValue(outcome && slot >= start && slot < end && nonzero(evidenceHash), 'Invalid evidence or reporting window.');
      return { outcome, slot, evidenceHash };
    }

    function votesAt(offset, roster, start, end) {
      return roster.flatMap((publisher, index) => {
        const vote = evidenceAt(offset + index * 48, 48, start, end);
        return vote ? [{ publisher, ...vote }] : [];
      });
    }

    const reports = votesAt(288, fields.publishers, fields.cutoff, fields.reportBy);
    const proposal = findAuraReportQuorum(reports);
    const challenges = [];
    const reviews = withReviews ? votesAt(784, fields.reviewers, fields.challengeBy, fields.resolveBy) : [];
    if (withReviews) {
      for (let index = 0; index < 3; index++) {
        const offset = 544 + index * 80;
        const alternative = evidenceAt(offset, 80, fields.reportBy, fields.challengeBy);
        if (!alternative) continue;
        const challenger = key(offset + 48);
        requireValue(challengeIndex(fields, challenger) === index, 'Invalid challenger for this slot.');
        requireAlternative(proposal, alternative);
        challenges.push({ challenger, ...alternative });
      }
      for (const vote of reviews) requireCandidate(proposal, challenges, vote);
    }

    // A challenged proposal loses all authority. Only a fresh review quorum can pay out.
    const quorum = challenges.length ? findAuraReportQuorum(reviews) : proposal;
    const closeAt = challenges.length ? fields.resolveBy : withReviews && proposal ? fields.challengeBy : fields.reportBy;
    const finalSlot = word(48);
    let payout = null;
    if (status !== LIVE) {
      const expectedStatus = quorum?.verdict ?? (challenges.length ? UNRESOLVED_DISPUTE : NO_QUORUM);
      requireValue(finalSlot >= closeAt && status === expectedStatus,
        'Recorded settlement does not match its reports or deadline.');
      payout = auraProofPayout(fields, names.get(status));
    } else {
      requireValue(finalSlot === 0n, 'A funded market cannot carry a settlement slot.');
    }
    const record = { program, market, ...fields, termsHash, nonce, status: labels.get(status), finalSlot, reports, quorum, payout,
      ...(withReviews && { proposal, challenges, reviews, closeAt }) };
    if (!independent) return record;
    const yes = word(936), no = word(944);
    requireValue(yes <= 1n && no <= 1n && (payout || (yes === 0n && no === 0n)), 'Invalid market release flags.');
    // The decision fixes the stake allocation. Only a release moves those
    // lamports and returns the recipient's independently funded reserve.
    return { ...record, released: { yes: yes === 1n, no: no === 1n }, due: {
      yes: payout && yes === 0n ? payout.yesAmount + fields.walletReserve : 0n,
      no: payout && no === 0n ? payout.noAmount + fields.walletReserve : 0n,
    } };
  }

  async function readAccount(program, market, account, observedSlot) {
    const message = 'Expected a finalized account owned by the trusted Aura program.';
    requireValue(account?.owner === address(program) && account.executable === false, message);
    const maxSize = independent ? AURA_INDEPENDENT_MARKET_SIZE : AURA_CHALLENGE_MARKET_SIZE;
    const record = await decode(program, market, accountBytes(account, maxSize, message));
    if (observedSlot !== undefined) {
      const slot = Number.isSafeInteger(observedSlot) ? BigInt(observedSlot) : observedSlot;
      requireValue(isU64(slot), 'Invalid Aura account snapshot slot.');
      const entries = [...record.reports, ...(record.challenges ?? []), ...(record.reviews ?? [])];
      requireValue(record.finalSlot <= slot && entries.every(entry => entry.slot <= slot),
        'The recorded settlement or report postdates the account snapshot.');
    }
    return record;
  }

  return { prepare, fund, report, challenge, review, ...(independent ? { finalize, release } : { close }), decode, readAccount };
}
