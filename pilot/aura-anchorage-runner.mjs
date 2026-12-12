import { createAuraProofMarketCodec, hashAuraDocument } from '../aura-proof-market-codec.mjs';
import { anchorageEventId } from './aura-anchorage-discovery.mjs';
import { getBoardWagerEvent, readBoardWagerTerms, replayBoardWagerEvidence } from './aura-board-wager.mjs';
import { readUpcomingBytes, upcomingEvidenceLimit } from './aura-upcoming-evidence.mjs';
import { hex } from './direct-wire.js';
import { PROOF_MARKET_PROGRAM } from './aura-market-deployment.js';

export { anchorageEventId };
export const anchorageReporters = Object.freeze([
  'BuFKQrcEg2EXdTPpSZur6reNdNdCeS42zHBJbSeYCvCT',
  '2TrxJRCu7CVTx1AzT35RzyDHYvDQ18YZoBPAAwpkzc74',
  '8VdyEtBUCv3iHFaZmENRyfvg6dspezsqdodEke7146Sp',
]);
export const anchorageEnd = Date.parse('2026-12-17T00:00:00Z');
const event = getBoardWagerEvent(anchorageEventId);
export const anchorageStart = Date.parse(event.resolvesAfter);
const selectThrough = Date.parse(event.captureThrough) + 60 * 60_000;
const evidenceUrl = 'https://markets.foundraaura.com/api/aura-upcoming-evidence?id=' + anchorageEventId;
const archiveLimit = 4 * Math.ceil(upcomingEvidenceLimit / 3) + 32_768;
const maxAttempts = 2;
const fee = 5_000;

function requireValue(condition, message) {
  if (!condition) throw new Error(message);
}

async function readArchive(fetchEvidence) {
  const response = await fetchEvidence(evidenceUrl, { redirect: 'manual', signal: AbortSignal.timeout(8_000) });
  if (response.status === 404) return null;
  requireValue(response.ok && response.headers.get('Content-Type')?.startsWith('application/json'),
    'Anchorage archive unavailable');
  return readUpcomingBytes(response, archiveLimit);
}

function expectedReport(report, observation) {
  return report?.outcome === observation.verdict && hex(report.evidenceHash) === observation.evidenceSha256;
}

function finalReport(snapshot, observation, reporters) {
  const { record } = snapshot;
  const matching = record.reports.filter(report => expectedReport(report, observation));
  return reporters.slice(0, 2).every(reporter => matching.some(report => report.publisher === reporter));
}

async function findClose(request, snapshot, journaled) {
  const { record, market } = snapshot;
  if (journaled) {
    const [status] = (await request('getSignatureStatuses', [[journaled], { searchTransactionHistory: true }])).value;
    if (status?.confirmationStatus === 'finalized' && !status.err && BigInt(status.slot) === record.finalSlot) return journaled;
  }
  const atClose = (await request('getSignaturesForAddress', [market, { commitment: 'finalized', limit: 20 }]))
    .filter(item => !item.err && BigInt(item.slot) === record.finalSlot);
  return atClose.length === 1 ? atClose[0].signature : null;
}

async function verifyClose({ request, sdk, snapshot, observation, signature }) {
  const { record, market, account } = snapshot;
  const tx = await request('getTransaction', [signature, { commitment: 'finalized', encoding: 'json', maxSupportedTransactionVersion: 0 }]);
  if (!tx) return null;
  const message = tx.transaction?.message;
  const keys = message?.accountKeys;
  const meta = tx.meta;
  const expected = createAuraProofMarketCodec(sdk).close(record);
  requireValue(Array.isArray(keys) && Array.isArray(message.instructions) && tx.transaction.signatures[0] === signature &&
    BigInt(tx.slot) === record.finalSlot && !meta?.err && Number.isSafeInteger(meta?.fee), 'Close is not a finalized successful wager transaction');
  const instruction = message.instructions.find(ix => keys[ix.programIdIndex] === PROOF_MARKET_PROGRAM);
  requireValue(instruction && instruction.data === sdk.getBase58Decoder().decode(expected.data) &&
    JSON.stringify(instruction.accounts.map(index => keys[index])) === JSON.stringify(expected.accounts.map(item => item.address)),
  'Finalized close instruction differs from the selected wager');
  requireValue(record.status === 'paid-' + observation.verdict &&
    record.quorum?.outcome === observation.verdict && hex(record.quorum.evidenceHash) === observation.evidenceSha256,
  'Finalized verdict differs from the captured NOAA replay');
  const pot = record.yesStake + record.noStake;
  const net = address => {
    const index = keys.indexOf(address);
    const prior = meta.preBalances?.[index];
    const after = meta.postBalances?.[index];
    requireValue(Number.isSafeInteger(prior) && Number.isSafeInteger(after), 'Close balances unavailable');
    return BigInt(after) - BigInt(prior) + (index === 0 ? BigInt(meta.fee) : 0n);
  };
  const yes = observation.verdict === 'yes' ? pot : 0n;
  const no = pot - yes;
  requireValue(net(record.yesWallet) === yes && net(record.noWallet) === no && net(market) === -pot &&
    Number.isSafeInteger(account.lamports) && meta.postBalances[keys.indexOf(market)] <= account.lamports,
  'Finalized balance changes differ from promised payout');
  return { market, closeSignature: signature, finalizedSlot: String(record.finalSlot), verdict: observation.verdict,
    reading: observation.displayValue, evidenceSha256: observation.evidenceSha256,
    yesWallet: record.yesWallet, noWallet: record.noWallet, payoutLamports: { yes: String(yes), no: String(no) },
    networkFeeLamports: meta.fee, retainedLamports: meta.postBalances[keys.indexOf(market)] };
}

async function sendOnce({ step, build, request, journal, state, sdk }) {
  const earlier = state.attempts[step] ?? [];
  const pending = earlier.at(-1);
  if (pending) {
    const [status] = (await request('getSignatureStatuses', [[pending.signature], { searchTransactionHistory: true }])).value;
    if (status) {
      if (status.confirmationStatus === 'finalized' && status.err) return 'transaction-failed';
      return 'awaiting-finality';
    }
    const height = await request('getBlockHeight', [{ commitment: 'finalized' }]);
    requireValue(Number.isSafeInteger(height), 'Invalid finalized block height');
    if (BigInt(height) <= BigInt(pending.lastValidBlockHeight)) return 'awaiting-finality';
  }
  if (earlier.length >= maxAttempts) return 'retry-limit';
  const tx = await build();
  sdk.assertIsFullySignedTransaction(tx);
  const signature = sdk.getSignatureFromTransaction(tx);
  const lastValidBlockHeight = tx.lifetimeConstraint?.lastValidBlockHeight;
  requireValue(typeof lastValidBlockHeight === 'bigint' && lastValidBlockHeight > 0n, 'Missing signed transaction lifetime');
  const attempt = { signature, lastValidBlockHeight: String(lastValidBlockHeight) };
  state.attempts[step] = [...earlier, attempt];
  await journal.save(state);
  const signedWire = sdk.getBase64EncodedWireTransaction(tx);
  const sent = await request('sendTransaction', [signedWire,
    { encoding: 'base64', maxRetries: 2, skipPreflight: false, preflightCommitment: 'confirmed' }]);
  requireValue(sent === signature, 'RPC returned an unexpected signature');
  return 'submitted';
}

function quoteAndSign({ signer, request, capture, sdk }) {
  return async (transaction, payer) => {
    requireValue(payer === signer.address, 'Unexpected devnet fee payer');
    const quote = await request('getFeeForMessage', [sdk.getBase64Decoder().decode(transaction.messageBytes), { commitment: 'confirmed' }]);
    requireValue(quote?.value === fee, 'Reporter transaction fee differs from the devnet cap');
    const balance = (await request('getBalance', [payer, { commitment: 'confirmed' }])).value;
    requireValue(Number.isSafeInteger(balance) && balance >= 329_600 + fee, 'Reporter has insufficient test SOL');
    const [signatures] = await signer.signTransactions([transaction]);
    return capture({ ...transaction, signatures: { ...transaction.signatures, ...signatures } });
  };
}

export async function runAnchorageSettlement({
  now, journal, discover, chain, request, loadSigners, sdk, fetchEvidence = fetch, reporters = anchorageReporters,
}) {
  if (now < anchorageStart) return { status: 'awaiting-observation' };
  const state = await journal.read() ?? { attempts: {} };
  if (state.receipt) return { status: 'verified-payout', receipt: state.receipt };
  if (now >= anchorageEnd) return { status: 'automation-ended', market: state.market };

  let bytes = await journal.archive();
  if (!bytes) {
    bytes = await readArchive(fetchEvidence);
    if (!bytes) return { status: now > selectThrough ? 'no-archived-outcome' : 'awaiting-archive' };
  }
  if (!state.market) {
    if (now > selectThrough) return { status: 'selection-window-ended' };
    const found = await discover({ request, reporters, now });
    if (found.status !== 'unique') return { status: found.status === 'ambiguous' ? 'ambiguous-markets' : 'no-funded-market' };
    const board = await readBoardWagerTerms(found.termsDocument);
    requireValue(board?.event.id === anchorageEventId, 'Unexpected event terms for selected wager');
    const observation = await replayBoardWagerEvidence(board, bytes, { now });
    await journal.saveArchive(bytes);
    state.market = found.market;
    state.terms = found.termsDocument;
    state.observation = observation;
    await journal.save(state);
  }

  const board = await readBoardWagerTerms(state.terms);
  const observation = await replayBoardWagerEvidence(board, bytes, { now });
  requireValue(board?.event.id === anchorageEventId &&
    state.observation.verdict === observation.verdict && state.observation.evidenceSha256 === observation.evidenceSha256,
  'The archived evidence differs from the pinned replay');
  const snapshot = await chain.exportRecord(state.market);
  const { record, market, finalizedSlot } = snapshot;
  requireValue(market === state.market && JSON.stringify(record.publishers) === JSON.stringify(reporters), 'The selected market roster differs');
  requireValue(hex(record.termsHash) === hex(await hashAuraDocument(state.terms)), 'Unexpected committed terms');

  if (record.payout) {
    if (!finalReport(snapshot, observation, reporters)) return { status: 'settled-without-required-reports', market };
    const signature = await findClose(request, snapshot, state.attempts.close?.at(-1)?.signature);
    if (!signature) return { status: 'awaiting-close-receipt', market };
    const receipt = await verifyClose({ request, sdk, snapshot, observation, signature });
    if (!receipt) return { status: 'awaiting-close-receipt', market };
    state.receipt = receipt;
    await journal.save(state);
    return { status: 'verified-payout', receipt };
  }

  const slot = BigInt(finalizedSlot);
  if (slot < record.cutoff) return { status: 'awaiting-chain-cutoff', market };
  const index = reporters.slice(0, 2).findIndex(reporter => !record.reports.some(report => report.publisher === reporter));
  for (const report of record.reports) {
    if (reporters.slice(0, 2).includes(report.publisher) && !expectedReport(report, observation)) {
      return { status: 'conflicting-reporter', market };
    }
  }
  if (index >= 0 && slot >= record.reportBy) return { status: 'reporting-window-ended', market };
  if (index < 0 && slot < record.reportBy) return { status: 'awaiting-close-window', market };
  requireValue(index >= 0 || finalReport(snapshot, observation, reporters), 'Matching reports must finalize before close');

  const step = index < 0 ? 'close' : 'report-' + (index + 1);
  requireValue(chain.mode === 'prepare-only', 'The managed signer requires the prepare-only transaction path');
  const status = await sendOnce({ step, request, journal, state, sdk, build: async () => {
    const signers = await loadSigners();
    requireValue(signers.length === reporters.length && signers.every((s, i) => s.address === reporters[i]), 'Custody keys differ from the published devnet roster');
    const signer = signers[Math.max(0, index)];
    let prepared;
    const sign = quoteAndSign({ signer, request, sdk, capture: tx => { prepared = tx; return tx; } });
    if (index < 0) await chain.close(market, signer.address, sign);
    else await chain.report(market, signer.address, observation.verdict, bytes, sign, state.terms);
    requireValue(prepared, 'The authorized instruction did not produce a signed transaction');
    return prepared;
  } });
  return { status, step, market };
}
