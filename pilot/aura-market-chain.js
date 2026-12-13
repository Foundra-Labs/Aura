import { AURA_PROOF_MARKET_SIZE, createAuraProofMarketCodec, hashAuraDocument, verifyAuraProgram } from '../aura-proof-market-codec.mjs';
import { readBlockTerms } from './aura-market-catalog.js';
import { liveChallenges, readLiveChallenge } from './aura-live-challenges.js';
import { boardWagerDeadlines, readBoardWagerTerms, replayBoardWagerEvidence } from './aura-board-wager.mjs';
import { readWagerPricing } from './aura-moneyline.js';
import { createDevnetRequest, DEVNET_GENESIS } from './direct-chain.js';
import { SYSTEM, amount, hex, requireSignature, requireValue, same, toBase64 } from './direct-wire.js';

const format = 'foundra-aura/proof-market/v1';
const utf8 = new TextEncoder();
const text = new TextDecoder('utf-8', { fatal: true });
const bytes = value => Uint8Array.from(atob(value), char => char.charCodeAt(0));
const offerMessages = {
  funded: 'This market is already funded. Open the settlement verifier to follow it.',
  'acceptance-expired': 'The offer expired. Create a new offer.',
  'pick-closed': 'This board pick is closed. Choose an upcoming pick.',
  'signature-expired': 'The wallet signature expired. Ask the Yes wallet to sign a fresh invite.',
  'quote-changed': 'The funding quote changed. Request a fresh invite.',
};

export function shareMarketInvite(url, invite, approval) {
  const token = toBase64(utf8.encode(JSON.stringify({ invite, approval })))
    .replaceAll('+', '-').replaceAll('/', '_').replace(/=+$/, '');
  const link = new URL(url);
  link.search = '';
  link.hash = new URLSearchParams({ invite: token }).toString();
  return link.href;
}

export function readMarketInvite(value) {
  const token = new URLSearchParams(new URL(value.trim()).hash.slice(1)).get('invite');
  requireValue(/^[A-Za-z0-9_-]{1,10000}$/.test(token ?? ''), 'Use an Aura v3 invitation link.');
  return JSON.parse(text.decode(bytes(token.replaceAll('-', '+').replaceAll('_', '/'))));
}

function integer(value, label) {
  requireValue(Number.isSafeInteger(value) && value >= 0, `Invalid devnet ${label}.`);
  return BigInt(value);
}

function compile(sdk, instruction, payer, quote) {
  const lifetime = { blockhash: sdk.blockhash(quote.blockhash), lastValidBlockHeight: amount(quote.lastValidBlockHeight) };
  return sdk.compileTransaction(sdk.pipe(sdk.createTransactionMessage({ version: 0 }),
    input => sdk.setTransactionMessageFeePayer(sdk.address(payer), input),
    input => sdk.setTransactionMessageLifetimeUsingBlockhash(lifetime, input),
    input => sdk.appendTransactionMessageInstructions([instruction], input)));
}

export async function documentChecks(record, terms, evidence) {
  const status = async (document, digest) => !document?.length ? 'missing' :
    same(await hashAuraDocument(document), digest) ? 'matched' : 'mismatch';
  const termsStatus = await status(terms, record.termsHash);
  const evidenceStatus = record.quorum ? await status(evidence, record.quorum.evidenceHash) :
    record.payout ? 'no-quorum' : 'awaiting';
  return { terms: termsStatus, evidence: evidenceStatus,
    complete: Boolean(record.payout && termsStatus === 'matched' && ['matched', 'no-quorum'].includes(evidenceStatus)) };
}

export function createMarketChain(program, request = createDevnetRequest(), expectedBinaryHash,
  { now = Date.now, sdk = globalThis.solanaWeb3 } = {}) {
  const codec = createAuraProofMarketCodec(sdk);
  let network;
  let trustedProgram;
  let checkedAt = 0;
  const configured = () => requireValue(typeof program === 'string' && sdk.isAddress(program),
    'The trusted Aura v3 devnet deployment is pending.');

  async function rpc(method, params = []) {
    configured();
    network ??= request('getGenesisHash', []).then(genesis => {
      requireValue(genesis === DEVNET_GENESIS, 'The RPC must identify as Solana devnet.');
    }).catch(error => { network = undefined; throw error; });
    await network;
    return request(method, params);
  }

  async function checkProgram() {
    if (checkedAt && Date.now() - checkedAt > 30_000) {
      trustedProgram = undefined;
      checkedAt = 0;
    }
    const getAccount = async key => (await rpc('getAccountInfo', [key, { commitment: 'finalized', encoding: 'base64' }])).value;
    trustedProgram ??= verifyAuraProgram(sdk, program, getAccount, expectedBinaryHash).then(deployment => {
      checkedAt = Date.now();
      return deployment;
    }).catch(error => { trustedProgram = undefined; throw error; });
    return trustedProgram;
  }

  async function clock(commitment = 'confirmed') {
    return integer(await rpc('getSlot', [{ commitment }]), 'slot');
  }

  async function rentQuote() {
    return integer(await rpc('getMinimumBalanceForRentExemption', [AURA_PROOF_MARKET_SIZE, { commitment: 'confirmed' }]), 'rent');
  }

  async function recentBlockhash() {
    const { value } = await rpc('getLatestBlockhash', [{ commitment: 'confirmed' }]);
    return { blockhash: sdk.blockhash(value.blockhash), lastValidBlockHeight: String(integer(value.lastValidBlockHeight, 'block height')) };
  }

  async function feeQuote(transaction) {
    const { value } = await rpc('getFeeForMessage', [toBase64(transaction.messageBytes), { commitment: 'confirmed' }]);
    return integer(value, 'transaction fee');
  }

  async function openingStatus(market) {
    const deployment = await checkProgram();
    const { context, value } = await rpc('getAccountInfo', [market.market, { commitment: 'confirmed', encoding: 'base64' }]);
    const slot = integer(context?.slot, 'slot');
    requireValue(!deployment || deployment.deploymentSlot <= slot, 'The verified program postdates this account snapshot.');
    if (value?.owner === program) {
      await codec.readAccount(program, market.market, value, slot);
      return 'funded';
    }
    requireValue(value === null || (value?.owner === SYSTEM && value.executable === false &&
      value.data?.[0] === '' && value.data[1] === 'base64'),
      'Another account occupies this market address.');
    return market.acceptBy > slot ? 'available' : 'acceptance-expired';
  }

  async function send(transaction) {
    sdk.assertIsFullySignedTransaction(transaction);
    const id = sdk.getSignatureFromTransaction(transaction);
    const submitted = await rpc('sendTransaction', [sdk.getBase64EncodedWireTransaction(transaction),
      { encoding: 'base64', skipPreflight: false, preflightCommitment: 'confirmed', maxRetries: 2 }]);
    requireValue(submitted === id, 'Devnet returned an unexpected signature.');
    return id;
  }

  async function closeTransaction(record, payer) {
    requireValue(record.program === program && record.status === 'funded' && await clock() >= record.reportBy,
      'Close is available after reporting ends.');
    return compile(sdk, codec.close(record), payer, await recentBlockhash());
  }

  async function exportRecord(market, { allowMissing = false } = {}) {
    const deployment = await checkProgram();
    const key = sdk.address(market);
    const { context, value } = await rpc('getAccountInfo', [key, { commitment: 'finalized', encoding: 'base64' }]);
    const slot = integer(context?.slot, 'slot');
    requireValue(!deployment || deployment.deploymentSlot <= slot, 'The verified program postdates this account snapshot.');
    if (allowMissing && value === null) return null;
    const record = await codec.readAccount(program, key, value, slot);
    return { program, market: key, finalizedSlot: context.slot, account: value, record };
  }

  async function read(market) {
    return (await exportRecord(market)).record;
  }

  async function finalizedBlock(slot, cutoff) {
    const block = await rpc('getBlock', [slot, { commitment: 'finalized', encoding: 'json',
      transactionDetails: 'signatures', rewards: false, maxSupportedTransactionVersion: 0 }]);
    requireValue(block && Number.isSafeInteger(block.parentSlot) && block.parentSlot >= 0 && block.parentSlot < cutoff &&
      Array.isArray(block.signatures) && new Set(block.signatures).size === block.signatures.length &&
      block.signatures.every(sdk.isSignature), 'The first finalized block or its transaction list could not be verified.');
    return { blockhash: sdk.blockhash(block.blockhash), parentSlot: block.parentSlot, signatures: block.signatures };
  }

  function boardOpen(board) {
    return !board || now() < Date.parse(board.event.closesAt);
  }

  async function marketBoardWager(market) {
    const terms = await committedTerms(market, market.termsDocument);
    return readBoardWagerTerms(terms);
  }

  async function committedTerms(record, document) {
    const terms = document instanceof Uint8Array ? Uint8Array.from(document) : document;
    requireValue((typeof terms === 'string' || terms instanceof Uint8Array) && terms.length > 0 &&
      same(await hashAuraDocument(terms), record.termsHash), 'Provide the exact committed market terms.');
    return terms;
  }

  async function review(invite) {
    configured();
    requireValue(invite?.format === format && invite.program === program, 'The invitation uses a different Aura program.');
    requireValue(typeof invite.termsDocument === 'string' && utf8.encode(invite.termsDocument).length <= 4000,
      'The invitation must include the exact terms document.');
    const expected = await codec.prepare({ ...invite, nonce: bytes(invite.nonce),
      acceptBy: amount(invite.acceptBy), cutoff: amount(invite.cutoff), reportBy: amount(invite.reportBy),
      yesStake: amount(invite.yesStake), noStake: amount(invite.noStake) });
    requireValue(expected.market === invite.market, 'The invitation changed the committed market terms.');
    readWagerPricing(invite.termsDocument, expected.yesStake, expected.noStake);
    const boardWager = await readBoardWagerTerms(invite.termsDocument);
    return { ...expected, termsDocument: invite.termsDocument, ...(boardWager && { boardWager }) };
  }

  function funding(market, quote) {
    requireValue(quote?.market === market.market, 'The funding quote belongs to a different market.');
    return compile(sdk, codec.fund(market, amount(quote.rent)), market.yesWallet, quote);
  }

  async function validateApproval(market, approval) {
    const expected = funding(market, approval?.quote);
    requireValue(typeof approval.transaction === 'string' && approval.transaction.length <= 1644, 'Invalid wallet approval.');
    const wire = bytes(approval.transaction);
    const actual = sdk.getTransactionDecoder().decode(wire);
    requireValue(same(actual.messageBytes, expected.messageBytes) && actual.signatures[market.noWallet] === null,
      'The signing message changed the reviewed terms.');
    requireValue(same(wire, sdk.getTransactionEncoder().encode(actual)), 'Invalid wallet approval encoding.');
    await requireSignature(actual, market.yesWallet, actual.signatures[market.yesWallet], sdk);
    return actual;
  }

  async function signReviewed(transaction, signer, sign) {
    const expected = { ...transaction, messageBytes: Uint8Array.from(transaction.messageBytes),
      signatures: Object.fromEntries(Object.entries(transaction.signatures).map(([address, signature]) =>
        [address, signature && Uint8Array.from(signature)])) };
    const signed = await sign(transaction, signer);
    requireValue(signed?.messageBytes instanceof Uint8Array && same(expected.messageBytes, signed.messageBytes),
      'The signer changed the reviewed transaction.');
    const signature = signed.signatures?.[signer];
    requireValue(signature instanceof Uint8Array && signature.length === 64, 'Invalid approval for the reviewed transaction.');
    const verified = Uint8Array.from(signature);
    await requireSignature(expected, signer, verified, sdk);
    return { ...expected, signatures: { ...expected.signatures, [signer]: verified } };
  }

  async function quote(market) {
    const board = await marketBoardWager(market);
    requireValue(boardOpen(board), offerMessages['pick-closed']);
    const status = await openingStatus(market);
    requireValue(status === 'available', offerMessages[status]);
    const [lifetime, rent] = await Promise.all([recentBlockhash(), rentQuote()]);
    const quote = { market: market.market, rent: String(rent), ...lifetime };
    const fee = await feeQuote(funding(market, quote));
    requireValue(boardOpen(board), offerMessages['pick-closed']);
    return { ...quote, fee: String(fee) };
  }

  async function offerState(market, approval, publicQuote) {
    const transaction = await validateApproval(market, approval);
    const board = await marketBoardWager(market);
    if (publicQuote) {
      requireValue(board?.publicQuote === true, 'The maker did not authorize a public quote in the signed terms.');
      if (!boardOpen(board)) return { status: 'pick-closed' };
    }
    const status = await openingStatus(market);
    if (status !== 'available') return { status };
    if (!boardOpen(board)) return { status: 'pick-closed' };
    const valid = await rpc('isBlockhashValid', [approval.quote.blockhash, { commitment: 'confirmed' }]);
    if (valid?.value !== true) return { status: 'signature-expired' };
    const [rent, fee] = await Promise.all([rentQuote(), feeQuote(transaction)]);
    if (publicQuote) {
      const refreshed = await openingStatus(market);
      if (refreshed !== 'available') return { status: refreshed };
    }
    if (!boardOpen(board)) return { status: 'pick-closed' };
    if (rent !== amount(approval.quote.rent) || fee !== amount(approval.quote.fee)) return { status: 'quote-changed' };
    return { status: 'ready', transaction };
  }

  async function checkOffer(market, approval, { publicQuote = false } = {}) {
    const { status, transaction } = await offerState(market, approval, publicQuote);
    requireValue(status === 'ready', offerMessages[status]);
    return transaction;
  }

  async function observeBlock(record, observation) {
    const cutoff = Number(record.cutoff);
    const end = cutoff + 63;
    requireValue(Number.isSafeInteger(end) && cutoff > 0, 'The cutoff slot is outside the supported range.');
    requireValue(await clock('finalized') >= BigInt(end), 'Wait for the 64-slot observation window to finalize.');
    const slots = await rpc('getBlocks', [cutoff, end, { commitment: 'finalized', minContextSlot: end }]);
    requireValue(Array.isArray(slots) && slots.length > 0 && slots.every((slot, index) =>
      Number.isSafeInteger(slot) && slot >= cutoff && slot <= end && (!index || slots[index - 1] < slot)),
    'Devnet did not return a usable finalized block list for the observation window.');
    const slot = slots[0];
    const block = await finalizedBlock(slot, cutoff);
    const count = block.signatures.length;
    const verdict = count >= observation.minimumTransactions ? 'yes' : 'no';
    const signaturesSha256 = hex(await hashAuraDocument(JSON.stringify(block.signatures)));
    const document = JSON.stringify({
      format: observation.format, cutoff, slot, parentSlot: block.parentSlot, blockhash: block.blockhash,
      signaturesSha256, count, minimumTransactions: observation.minimumTransactions, verdict,
    });
    return { document, verdict, evidenceSha256: hex(await hashAuraDocument(document)), slot, count };
  }

  return {
    async makeInvite(input) {
      configured();
      readWagerPricing(input.termsDocument, input.yesStake, input.noStake);
      const board = await readBoardWagerTerms(input.termsDocument);
      requireValue(!board || input.challengeId === undefined, 'A board pick cannot use a fixed chain challenge.');
      const slot = await clock();
      const challenge = readLiveChallenge(input.challengeId);
      if (input.challengeId !== undefined) {
        requireValue(challenge && liveChallenges(Number(slot)).some(item => item.id === challenge.id),
          'This challenge is closed or unavailable. Choose a live challenge.');
        requireValue(readBlockTerms(input.termsDocument)?.minimumTransactions === challenge.minimumTransactions,
          'The challenge terms changed. Choose the live challenge again.');
      }
      let deadlines;
      if (board) deadlines = boardWagerDeadlines(board.event, slot, now());
      else if (challenge) deadlines = { acceptBy: BigInt(challenge.acceptBy), cutoff: BigInt(challenge.cutoff), reportBy: BigInt(challenge.reportBy) };
      else {
        const acceptBy = slot + BigInt(input.acceptSlots);
        const cutoff = acceptBy + BigInt(input.observeSlots);
        deadlines = { acceptBy, cutoff, reportBy: cutoff + BigInt(input.reportSlots) };
      }
      const { acceptBy, cutoff, reportBy } = deadlines;
      const market = await codec.prepare({ ...input, program, acceptBy, cutoff, reportBy });
      requireValue(boardOpen(board), offerMessages['pick-closed']);
      return { format, program, market: market.market, termsDocument: input.termsDocument,
        yesWallet: market.yesWallet, noWallet: market.noWallet, publishers: market.publishers,
        yesStake: String(market.yesStake), noStake: String(market.noStake), acceptBy: String(acceptBy), cutoff: String(cutoff),
        reportBy: String(reportBy), nonce: toBase64(market.nonce) };
    },
    review, quote, checkOffer, read,
    async inspectOffer(market, approval) {
      const { status } = await offerState(market, approval);
      return { status, message: offerMessages[status] };
    },
    async approve(market, reviewedQuote, sign, acceptsOdds) {
      requireValue(!readWagerPricing(market.termsDocument, market.yesStake, market.noStake) || acceptsOdds === true,
        'Agree to the exact wager odds before signing.');
      requireValue(reviewedQuote.market === market.market, 'Review the current market’s exact terms before signing.');
      const freshQuote = await quote(market);
      requireValue(freshQuote.rent === reviewedQuote.rent && freshQuote.fee === reviewedQuote.fee,
        'The funding costs changed. Review the updated quote before signing.');
      const board = await marketBoardWager(market);
      requireValue(boardOpen(board), offerMessages['pick-closed']);
      const result = await signReviewed(funding(market, freshQuote), market.yesWallet, sign);
      requireValue(boardOpen(board), offerMessages['pick-closed']);
      return { quote: freshQuote, transaction: sdk.getBase64EncodedWireTransaction(result) };
    },
    async fund(market, approval, sign, acceptsOdds) {
      requireValue(!readWagerPricing(market.termsDocument, market.yesStake, market.noStake) || acceptsOdds === true,
        'Agree to the exact wager odds before signing.');
      const board = await marketBoardWager(market);
      const transaction = await checkOffer(market, approval);
      requireValue(boardOpen(board), offerMessages['pick-closed']);
      const signed = await signReviewed(transaction, market.noWallet, sign);
      requireValue(boardOpen(board), offerMessages['pick-closed']);
      return send(signed);
    },
    async report(market, payer, outcome, evidence, sign, termsDocument) {
      const record = await read(market);
      const slot = await clock();
      requireValue(record.status === 'funded' && record.cutoff <= slot && slot < record.reportBy, 'The market is outside its reporting window.');
      requireValue(!record.reports.some(report => report.publisher === payer), 'Your report is already on chain.');
      const terms = await committedTerms(record, termsDocument);
      const board = await readBoardWagerTerms(terms);
      const block = readBlockTerms(terms);
      const receipt = evidence instanceof Uint8Array ? Uint8Array.from(evidence) : evidence;
      const evidenceHash = await hashAuraDocument(receipt);
      const instruction = codec.report(record, payer, outcome, evidenceHash);
      const replay = board ? await replayBoardWagerEvidence(board, receipt, { now: now() }) :
        block ? await observeBlock(record, block) : null;
      if (replay) requireValue(replay.verdict === outcome && replay.evidenceSha256 === hex(evidenceHash),
        'The report verdict must match the replayed source evidence.');
      const transaction = compile(sdk, instruction, payer, await recentBlockhash());
      return send(await signReviewed(transaction, payer, sign));
    },
    async close(market, payer, sign) {
      const record = await read(market);
      return send(await signReviewed(await closeTransaction(record, payer), payer, sign));
    },
    async quoteCloseCosts(record, payer) {
      const transaction = await closeTransaction(record, payer);
      const [fee, minimumRent] = await Promise.all([feeQuote(transaction), rentQuote()]);
      return {
        feePayer: payer,
        requiredSigners: Object.keys(transaction.signatures),
        networkFeeLamports: String(fee),
        rentExemptMinimumLamports: String(minimumRent),
      };
    },
    exportRecord,
    async replayBlockExample(record, termsDocument, evidenceDocument) {
      const terms = JSON.parse(termsDocument);
      const evidence = JSON.parse(evidenceDocument);
      const checks = await documentChecks(record, termsDocument, evidenceDocument);
      const cutoff = Number(record.cutoff);
      const slot = Number(evidence.blockSlot);
      requireValue(checks.complete && terms.source === 'Finalized Solana devnet block history' &&
        terms.cutoff === String(record.cutoff) && evidence.cutoff === terms.cutoff &&
        Number.isSafeInteger(terms.threshold) && terms.threshold >= 0 && Number.isSafeInteger(cutoff) &&
        Number.isSafeInteger(slot) && slot >= cutoff && slot <= cutoff + 63, 'Unexpected block example rule or evidence.');
      const block = await finalizedBlock(slot, cutoff);
      requireValue(block.blockhash === evidence.blockhash && String(block.parentSlot) === evidence.parentSlot,
        'The finalized block does not match the committed evidence.');
      const count = block.signatures.length;
      requireValue(evidence.bounds?.every(bound => bound === String(count)) && evidence.bounds.length === 2 &&
        record.quorum?.outcome === (count >= terms.threshold ? 'yes' : 'no'), 'The source observation does not match the recorded verdict.');
      return { slot, count };
    },
    async observeFinalizedBlock(record, termsDocument) {
      const observation = readBlockTerms(await committedTerms(record, termsDocument));
      requireValue(observation, 'Provide the exact committed Solana block terms.');
      return observeBlock(record, observation);
    },
  };
}
