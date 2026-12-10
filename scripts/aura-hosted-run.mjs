import assert from 'node:assert/strict';
import { mkdir, readFile, rename, writeFile } from 'node:fs/promises';
import { join, resolve } from 'node:path';
import { setTimeout as delay } from 'node:timers/promises';
import { getTransferSolInstruction } from '@solana-program/system';
import * as sdk from '@solana/kit';
import { AURA_PROOF_MARKET_SIZE } from '../aura-proof-market-client.mjs';
import { createAuraProofMarketCodec } from '../aura-proof-market-codec.mjs';
import { PROOF_MARKET_PROGRAM } from '../pilot/aura-market-deployment.js';
import { verifyDeployment, verifyPilot } from './aura-hosted-audit.mjs';
import { claimFoundraFaucet, readFoundraFaucet } from './aura-hosted-foundra-faucet.mjs';
import { createPacedDevnetRpc } from './aura-hosted-devnet-rpc.mjs';
import { InviteBlockhashTooOld } from './aura-hosted-browser.mjs';
import { waitForExpiredFunding, withExpiredFundingRetry } from './aura-hosted-funding-retry.mjs';

const hostedOrigin = 'https://markets.foundraaura.com';
const hostedPath = '/markets/';
const manifestFormat = 'foundra-aura/devnet-pilot-audit/v1';
const faucetLamports = 50_000_000n;
const pilotLamports = 20_000_000n;
const traderBudget = 4_000_000n;
const publisherBudget = 1_000_000n;
const maxRentLamports = 2_850_000n;
const maxFeeLamports = 20_000n;
// Use explicit devnet deadlines with time for the full 64-slot window and two finalized reports.
const pilotDeadlines = { acceptSlots: 375, observeSlots: 60, reportSlots: 720 };
const deadline = Date.now() + 30 * 60_000;
const roles = ['a1', 'a2', 'b1', 'b2', 'p1', 'p2', 'p3', 'relayer'];

const stringify = value => JSON.stringify(value, (_, field) => typeof field === 'bigint' ? String(field) : field, 2) + '\n';
const timeout = () => ({ abortSignal: AbortSignal.timeout(15_000) });
const rpc = createPacedDevnetRpc();
const codec = createAuraProofMarketCodec(sdk);

class UnobservedExpiredTransaction extends Error {
  constructor(signature, retireAfterBlockHeight, blockhash) {
    super('The blockhash expired without an observed transaction.');
    this.name = 'UnobservedExpiredTransaction';
    this.signature = signature;
    this.retireAfterBlockHeight = retireAfterBlockHeight;
    this.blockhash = blockhash;
  }
}

function failure(error) {
  // Do not log Playwright errors, invite URLs, browser state, or signed wire transactions.
  const type = ['AbortError', 'AssertionError', 'InviteBlockhashTooOld', 'SolanaError', 'TimeoutError', 'TypeError',
    'UnobservedExpiredTransaction'].includes(error?.name) ? error.name : 'Error';
  const rpcCode = error?.context?.__code;
  const httpStatus = error?.context?.statusCode;
  return {
    type,
    ...(Number.isSafeInteger(rpcCode) ? { rpcCode } : {}),
    ...(rpcCode === sdk.SOLANA_ERROR__RPC__TRANSPORT_HTTP_ERROR && Number.isInteger(httpStatus) &&
      httpStatus >= 300 && httpStatus <= 599 ? { httpStatus } : {}),
  };
}

function hostedLocation(hosted) {
  assert.equal(hosted?.origin, hostedOrigin);
  assert.equal(hosted?.pathname, hostedPath);
  return { origin: hostedOrigin, pathname: hostedPath };
}

async function observe(read, until = Date.now() + 45_000, { now = Date.now, sleep = delay } = {}) {
  while (true) {
    try {
      return await read();
    } catch (error) {
      if (now() + 2_000 >= until) throw error;
      await sleep(2_000);
    }
  }
}

async function waitForSlot(target, commitment, before) {
  while (Date.now() < deadline) {
    const slot = await observe(() => rpc.getSlot({ commitment }).send(timeout()));
    if (before !== undefined) assert.ok(slot < before, 'The reporting window expired.');
    if (slot >= target) return slot;
    await delay(8_000);
  }
  throw new Error('The finalized slot did not reach the target within the pilot budget.');
}

async function holdInviteForExpiryTest({ blockhash, expiresAtBlockHeight, acceptBy }) {
  const until = Math.min(deadline, Date.now() + 90_000);
  while (Date.now() < until) {
    const confirmed = await observe(() => rpc.getEpochInfo({ commitment: 'confirmed' }).send(timeout()), until);
    if (confirmed.blockHeight + 30n >= expiresAtBlockHeight) {
      assert.ok(confirmed.blockHeight < expiresAtBlockHeight && confirmed.absoluteSlot < BigInt(acceptBy),
        'The original invite passed its acceptance window before the test could exercise the expiry guard.');
      const validity = await rpc.isBlockhashValid(blockhash, {
        commitment: 'confirmed', minContextSlot: confirmed.absoluteSlot,
      }).send(timeout());
      assert.ok(validity.value === true && validity.context.slot >= confirmed.absoluteSlot,
        'The original invite blockhash could not be confirmed as still valid.');
      return confirmed;
    }
    await delay(1_000);
  }
  throw new Error('The original invite did not reach its near-expiry window within the test budget.');
}

async function finalized(signature, expiresAt, blockhash, { readRpc = rpc, now = Date.now, sleep = delay } = {}) {
  const until = now() + 150_000;
  const id = sdk.signature(signature);
  const readStatus = () => readRpc.getSignatureStatuses([id], { searchTransactionHistory: true }).send(timeout());
  const read = request => observe(request, until, { now, sleep });
  while (now() < until) {
    const { value: [status] } = await read(readStatus);
    if (status?.confirmationStatus === 'finalized') {
      assert.equal(status.err, null, 'The finalized transaction failed.');
      return status.slot;
    }
    if (!status && expiresAt !== undefined) {
      const height = await read(() => readRpc.getBlockHeight({ commitment: 'finalized' }).send(timeout()));
      if (height > expiresAt) {
        const { value: [lastStatus] } = await read(readStatus);
        if (lastStatus?.confirmationStatus === 'finalized') {
          assert.equal(lastStatus.err, null, 'The finalized transaction failed.');
          return lastStatus.slot;
        }
        if (!lastStatus) throw new UnobservedExpiredTransaction(id, expiresAt, blockhash);
      }
    }
    await sleep(4_000);
  }
  throw new Error('Could not establish transaction finality. Keep the recorded signature for read-only reconciliation.');
}

async function createEvidence(directory) {
  await mkdir(directory, { recursive: true, mode: 0o700 });
  const manifest = { format: manifestFormat, markets: [] };
  const progress = { format: 'foundra-aura/devnet-pilot-progress/v1', network: 'solana:devnet', synthetic: true, events: [] };
  let pending = Promise.resolve();

  function save(filename, value) {
    const snapshot = stringify(value);
    const file = join(directory, filename);
    pending = pending.then(async () => {
      await writeFile(file + '.tmp', snapshot, { mode: 0o600 });
      await rename(file + '.tmp', file);
    });
    return pending;
  }

  function event(step, details = {}) {
    progress.events.push({ step, time: new Date().toISOString(), ...details });
    console.log(JSON.stringify({ step, ...details }, (_, field) => typeof field === 'bigint' ? String(field) : field));
    return save('progress.json', progress);
  }

  function addMarket(entry) {
    manifest.markets.push(entry);
    return save('manifest.json', manifest);
  }

  return { event, save, addMarket, manifest, progress };
}

async function assertFreshWallet(wallet) {
  const [{ value: before }, history] = await Promise.all([
    rpc.getBalance(wallet, { commitment: 'finalized' }).send(timeout()),
    rpc.getSignaturesForAddress(wallet, { commitment: 'finalized', limit: 1 }).send(timeout()),
  ]);
  assert.ok(before === 0n && history.length === 0, 'The funding recipient must be an unused devnet wallet.');
}

async function verifyCredit({ signature, slot, sender, recipient, amount }) {
  const [credit, { value: balance }] = await Promise.all([
    observe(async () => {
      const transaction = await rpc.getTransaction(signature, {
        commitment: 'finalized', maxSupportedTransactionVersion: 0, encoding: 'json',
      }).send(timeout());
      assert.ok(transaction, 'The finalized devnet funding transaction is still unavailable.');
      return transaction;
    }),
    observe(() => rpc.getBalance(recipient, { commitment: 'finalized', minContextSlot: slot }).send(timeout())),
  ]);
  const keys = credit.transaction.message.accountKeys;
  const recipientIndex = keys.indexOf(recipient);
  assert.ok(credit.slot === slot && credit.transaction.signatures[0] === signature && credit.meta?.err === null &&
    (sender === undefined || keys[0] === sender) && recipientIndex > 0 &&
    credit.meta.preBalances[recipientIndex] === 0n && credit.meta.postBalances[recipientIndex] === amount &&
    credit.meta.preBalances[0] - credit.meta.postBalances[0] === amount + credit.meta.fee,
    'The finalized devnet transaction does not match the expected sender, credit, and fee.');
  assert.equal(balance, amount, 'The ephemeral recipient did not receive the exact test balance.');
  return credit.meta.fee;
}

async function transfer(source, destinations, label, evidence) {
  const { value: lifetime } = await observe(() => rpc.getLatestBlockhash({ commitment: 'confirmed' }).send(timeout()));
  const message = sdk.pipe(
    sdk.createTransactionMessage({ version: 0 }),
    value => sdk.setTransactionMessageFeePayerSigner(source, value),
    value => sdk.setTransactionMessageLifetimeUsingBlockhash(lifetime, value),
    value => sdk.appendTransactionMessageInstructions(destinations.map(({ wallet, amount }) => getTransferSolInstruction({
      source, destination: wallet, amount,
    })), value),
  );
  const compiled = sdk.compileTransaction(message);
  const encodedMessage = sdk.getBase64Decoder().decode(compiled.messageBytes);
  const { value: fee } = await rpc.getFeeForMessage(encodedMessage, { commitment: 'confirmed' }).send(timeout());
  assert.ok(fee !== null && fee <= maxFeeLamports, 'Transfer fee exceeds the devnet fee cap.');
  const transaction = await sdk.signTransactionMessageWithSigners(message);
  const signature = sdk.getSignatureFromTransaction(transaction);
  await evidence.event(`${label}-signed`, { signature, sender: source.address, feeLamports: fee, destinations,
    expiresAtBlockHeight: lifetime.lastValidBlockHeight });
  try {
    const returned = await rpc.sendTransaction(sdk.getBase64EncodedWireTransaction(transaction), {
      encoding: 'base64', skipPreflight: false, preflightCommitment: 'confirmed', maxRetries: 2n,
    }).send(timeout());
    assert.equal(returned, signature, 'The RPC returned a different transfer signature.');
  } catch (error) {
    await evidence.event(`${label}-response-unknown`, { signature, ...failure(error) });
  }
  return { signature, fee, slot: await finalized(signature, lifetime.lastValidBlockHeight) };
}

async function provision(wallets, evidence, { expiredInviteTest, acknowledgementTest, fundingSource }) {
  const roles = Object.keys(wallets);
  const relayer = wallets.relayer;
  const [rent, walletFloor] = await Promise.all([BigInt(AURA_PROOF_MARKET_SIZE), 0n].map(size => observe(
    () => rpc.getMinimumBalanceForRentExemption(size, { commitment: 'finalized' }).send(timeout()),
  )));
  assert.ok(rent <= maxRentLamports && traderBudget >= walletFloor + rent + 200_000n + maxFeeLamports,
    'The quoted rent exceeds the pilot budget.');
  if (expiredInviteTest) assert.ok(2n * (rent + 30_000n + maxFeeLamports) <= traderBudget,
    'The Yes wallet budget cannot cover both approval reservations at the quoted rent.');
  const destinations = roles.filter(role => role !== 'relayer' && !(acknowledgementTest && role.startsWith('p'))).map(role => ({
    wallet: wallets[role].address,
    amount: role.startsWith('p') ? publisherBudget : traderBudget,
  }));
  const total = destinations.reduce((sum, destination) => sum + destination.amount, 0n);
  assert.ok(publisherBudget >= walletFloor + 2n * maxFeeLamports && total + walletFloor + 4n * maxFeeLamports <= pilotLamports &&
    pilotLamports + walletFloor + maxFeeLamports <= faucetLamports, 'The funding cap does not cover rent-exempt wallets and fees.');

  await assertFreshWallet(relayer.address);
  if (fundingSource === 'solana-devnet-airdrop') {
    await evidence.event('official-devnet-airdrop-requested', { recipient: relayer.address, amountLamports: pilotLamports });
    const signature = await rpc.requestAirdrop(relayer.address, pilotLamports, { commitment: 'confirmed' }).send(timeout());
    await evidence.event('official-devnet-airdrop-signature', { signature, recipient: relayer.address });
    const slot = await finalized(signature);
    const fee = await verifyCredit({ signature, slot, recipient: relayer.address, amount: pilotLamports });
    await evidence.event('pilot-credit-finalized', { signature, slot, recipient: relayer.address,
      amountLamports: pilotLamports, networkFeeLamports: fee });
  } else {
    const donor = await sdk.generateKeyPairSigner();
    assert.ok(roles.every(role => wallets[role].address !== donor.address));
    const treasury = await readFoundraFaucet(evidence);
    const { value: treasuryBalance } = await observe(() => rpc.getBalance(treasury, { commitment: 'finalized' }).send(timeout()));
    assert.ok(treasuryBalance >= faucetLamports + maxFeeLamports, 'The verified devnet treasury does not cover the advertised grant.');
    await assertFreshWallet(donor.address);
    await evidence.event('pilot-funding-wait', { relayer: relayer.address, donor: donor.address, treasury,
      amountLamports: pilotLamports, quotedRentLamports: rent, walletRentExemptionLamports: walletFloor });

    const faucetSignature = await claimFoundraFaucet(evidence, donor.address);
    await evidence.event('faucet-signature', { signature: faucetSignature, recipient: donor.address });
    const faucetSlot = await finalized(faucetSignature);
    const faucetFee = await verifyCredit({ signature: faucetSignature, slot: faucetSlot, sender: treasury,
      recipient: donor.address, amount: faucetLamports });
    await evidence.event('faucet-finalized', { signature: faucetSignature, slot: faucetSlot, sender: treasury,
      recipient: donor.address, amountLamports: faucetLamports, networkFeeLamports: faucetFee });

    const credit = await transfer(donor, [{ wallet: relayer.address, amount: pilotLamports }], 'pilot-credit', evidence);
    assert.equal(await verifyCredit({ ...credit, sender: donor.address, recipient: relayer.address, amount: pilotLamports }), credit.fee);
    await evidence.event('pilot-credit-finalized', { signature: credit.signature, slot: credit.slot, sender: donor.address,
      recipient: relayer.address, amountLamports: pilotLamports, networkFeeLamports: credit.fee });
  }

  const { signature, fee, slot } = await transfer(relayer, destinations, 'distribution', evidence);
  const balances = await observe(() => rpc.getMultipleAccounts([...destinations.map(({ wallet }) => wallet), relayer.address], {
    commitment: 'finalized', encoding: 'base64', minContextSlot: slot,
  }).send(timeout()));
  for (const [index, destination] of destinations.entries()) assert.equal(balances.value[index]?.lamports, destination.amount);
  assert.equal(balances.value.at(-1)?.lamports, pilotLamports - total - fee);
  await evidence.event('distribution-finalized', { signature, slot, networkFeeLamports: fee });
}

export function createSubmissionTracker(evidence, finality) {
  const signed = new Map();
  const key = (action, market, wallet) => [action, market, wallet].join(':');
  let openingQueue = Promise.resolve();
  let relayerQueue = Promise.resolve();

  async function onSigned({ action, market, signature, wallet, feeLamports, blockhash, expiresAtBlockHeight, retireAfterBlockHeight }) {
    assert.ok(['approve', 'fund', 'report', 'close'].includes(action));
    sdk.address(market);
    sdk.address(wallet);
    const actorAction = key(action, market, wallet);
    assert.ok(!signed.has(actorAction), 'A hosted transaction has already been signed for this actor and market action.');
    const candidate = { signature: sdk.signature(signature), blockhash: sdk.blockhash(blockhash),
      expiresAtBlockHeight: BigInt(expiresAtBlockHeight), retireAfterBlockHeight: BigInt(retireAfterBlockHeight) };
    signed.set(actorAction, candidate);
    await evidence.event('hosted-signed', { action, market, wallet, signature, feeLamports, blockhash, expiresAtBlockHeight, retireAfterBlockHeight });
  }

  async function submit(action, market, wallet, useHosted) {
    let response;
    let resultError;
    try {
      response = await useHosted();
    } catch (error) {
      resultError = error;
      await evidence.event('hosted-response-unknown', { action, market, wallet, ...failure(error) });
    }
    const candidate = signed.get(key(action, market, wallet));
    if (!candidate) throw resultError ?? new Error('The hosted action produced no scoped signature.');
    if (response?.signature !== undefined) assert.equal(response.signature, candidate.signature, 'Hosted response signature did not match the signed transaction.');
    const slot = await finalized(candidate.signature, candidate.retireAfterBlockHeight, candidate.blockhash, finality);
    await evidence.event('hosted-finalized', { action, market, wallet, signature: candidate.signature, slot });
    return { response, signature: candidate.signature, slot };
  }

  function close(market, wallet, useHosted) {
    const current = relayerQueue.then(() => submit('close', market, wallet, useHosted));
    relayerQueue = current.catch(() => {});
    return current;
  }

  function open(work) {
    const current = openingQueue.then(work);
    openingQueue = current.catch(() => {});
    return current;
  }

  function getExpiredCandidate(error, market, yesWallet, noWallet) {
    const approval = signed.get(key('approve', market, yesWallet));
    const funding = signed.get(key('fund', market, noWallet));
    if (error instanceof InviteBlockhashTooOld && !funding && approval && approval.blockhash === error.blockhash) {
      return { market, ...approval, expiresAtBlockHeight: error.expiresAtBlockHeight };
    }
    if (error instanceof UnobservedExpiredTransaction && funding && approval?.signature === funding.signature &&
      approval.blockhash === funding.blockhash && error.signature === funding.signature && error.blockhash === funding.blockhash &&
      error.retireAfterBlockHeight === funding.retireAfterBlockHeight) {
      return { market, ...funding };
    }
  }

  return { onSigned, submit, open, close, getExpiredCandidate };
}

async function runRound(definition, sessions, wallets, submission, evidence) {
  const { name, yes, no, yesStake, noStake, publish, rematchOf, minimumTransactions = 1,
    expireOriginalInvite = false, dropFundingAcknowledgement = false } = definition;
  const yesWallet = wallets[yes].address;
  const noWallet = wallets[no].address;
  const feePayer = wallets.relayer.address;
  const publishers = [wallets.p1.address, wallets.p2.address, wallets.p3.address];
  let retirement;
  const { offer, opening } = await submission.open(async () => {
    let currentOffer;
    let retiredMarket;
    let nearExpiry;
    let expiryRefusalHeight;
    let finalizedBefore;
    return withExpiredFundingRetry({
      async attempt(attempt) {
        if (dropFundingAcknowledgement) assert.equal(attempt, 1, 'The acknowledgement test permits one offer.');
        assert.ok(Date.now() < deadline, 'The pilot budget has elapsed.');
        await evidence.event('round-start', { name, attempt, yesWallet, noWallet, yesStake, noStake, minimumTransactions, rematchOf });
        const offer = await sessions[yes].createOffer({
          invitee: noWallet, publishers, yesStake, noStake, minimumTransactions, ...pilotDeadlines,
          ...(dropFundingAcknowledgement ? { reportSlots: 120 } : {}),
        });
        currentOffer = offer;
        assert.ok(offer.market !== rematchOf && offer.market !== retiredMarket, 'The offer must use a fresh market.');
        if (retirement) assert.notEqual(offer.blockhash, retirement.candidate.blockhash, 'The replacement must use a fresh blockhash.');
        await evidence.event('round-offer', { name, attempt, market: offer.market, terms: offer.terms, acceptBy: offer.acceptBy,
          cutoff: offer.cutoff, reportBy: offer.reportBy, yesWallet, noWallet, yesStake, noStake, publishers,
          fundingRentLamports: offer.rent, fundingFeeLamports: offer.fee, blockhash: offer.blockhash,
          expiresAtBlockHeight: offer.expiresAtBlockHeight, rematchOf });
        const requireExpiryDecline = expireOriginalInvite && attempt === 1;
        if (requireExpiryDecline) {
          nearExpiry = await holdInviteForExpiryTest(offer);
          await evidence.event('original-invite-near-expiry', { name, market: offer.market, blockhash: offer.blockhash,
            expiresAtBlockHeight: offer.expiresAtBlockHeight, confirmedHeight: nearExpiry.blockHeight,
            confirmedSlot: nearExpiry.absoluteSlot });
        }
        const opening = await submission.submit('fund', offer.market, noWallet,
          () => sessions[no].accept(offer.invite, { requireExpiryDecline, dropFundingAcknowledgement }));
        return { offer, opening };
      },
      getExpiredCandidate(error) {
        if (!currentOffer || dropFundingAcknowledgement) return;
        if (expireOriginalInvite) {
          if (!(error instanceof InviteBlockhashTooOld) || error.blockhash !== currentOffer.blockhash ||
            error.expiresAtBlockHeight !== currentOffer.expiresAtBlockHeight || !nearExpiry ||
            typeof error.observedBlockHeight !== 'bigint' || error.observedBlockHeight + 40n <= error.expiresAtBlockHeight ||
            error.observedBlockHeight >= error.expiresAtBlockHeight) return;
          expiryRefusalHeight = error.observedBlockHeight;
        }
        return submission.getExpiredCandidate(error, currentOffer.market, yesWallet, noWallet);
      },
      async waitForExpiredFunding(candidate) {
        try {
          if (expireOriginalInvite) {
            finalizedBefore = await rpc.getEpochInfo({ commitment: 'finalized' }).send(timeout());
            assert.ok(finalizedBefore.blockHeight < candidate.expiresAtBlockHeight,
              'The test did not enter the retirement wait before finalized expiry.');
            await evidence.event('original-invite-retirement-wait', { name, ...candidate, expiryRefusalHeight,
              finalizedHeightBefore: finalizedBefore.blockHeight, finalizedSlotBefore: finalizedBefore.absoluteSlot });
          }
          return await waitForExpiredFunding(rpc, candidate, { deadline: Math.min(deadline, Date.now() + 150_000) });
        } catch (error) {
          await evidence.event('funding-retry-pending', { name, ...candidate, ...failure(error) });
          throw error;
        }
      },
      async onReplacement(candidate, finalizedSlot) {
        retiredMarket = candidate.market;
        if (expireOriginalInvite) {
          const after = await rpc.getEpochInfo({ commitment: 'finalized', minContextSlot: finalizedSlot }).send(timeout());
          assert.ok(finalizedBefore.absoluteSlot < finalizedSlot && after.absoluteSlot >= finalizedSlot &&
            after.blockHeight > candidate.expiresAtBlockHeight && after.blockHeight > candidate.retireAfterBlockHeight,
          'The replacement must follow finalized retirement of the original invite.');
          retirement = { candidate, finalizedSlot, finalizedHeightObserved: after.blockHeight };
        }
        await evidence.event('replace-expired-offer-once', { name, ...candidate, finalizedSlot,
          finalizedHeightObserved: retirement?.finalizedHeightObserved });
      },
    });
  });
  if (expireOriginalInvite) assert.ok(retirement && opening.slot > retirement.finalizedSlot,
    'Exactly one replacement must fund after the original is retired.');
  const { market, terms } = offer;
  if (opening.response) {
    assert.equal(opening.response.market, market);
    assert.equal(opening.response.terms, terms);
  }
  const { value } = await observe(() => rpc.getAccountInfo(sdk.address(market), {
    commitment: 'finalized', encoding: 'base64', minContextSlot: opening.slot,
  }).send(timeout()));
  const { cutoff, reportBy, status } = await codec.readAccount(PROOF_MARKET_PROGRAM, market, value);
  assert.equal(cutoff, BigInt(offer.cutoff));
  assert.equal(reportBy, BigInt(offer.reportBy));
  assert.equal(status, 'funded');

  const reports = [];
  let source;
  let reportError;
  if (publish) {
    try {
      await waitForSlot(cutoff + 63n, 'finalized', reportBy);
      for (const role of ['p1', 'p2']) {
        const publisher = wallets[role].address;
        const { document, verdict, evidenceSha256 } = await sessions[role].observe({ market, terms });
        const observed = { evidence: document, verdict, evidenceSha256 };
        assert.ok(['yes', 'no'].includes(observed.verdict) && typeof observed.evidence === 'string' && observed.evidence.length > 0,
          'Hosted source did not return exact finalized block evidence.');
        if (source) assert.deepEqual([observed.verdict, observed.evidence], [source.verdict, source.evidence]);
        else source = observed;
        await evidence.event('hosted-source-observed', { market, publisher, verdict: observed.verdict, evidence: observed.evidence,
          evidenceSha256: observed.evidenceSha256 });
        const result = await submission.submit('report', market, publisher, () => sessions[role].report({ market, terms }));
        if (result.response) assert.deepEqual([result.response.verdict, result.response.evidence], [source.verdict, source.evidence]);
        reports.push({ signature: result.signature, feePayer: publisher, publisher, evidence: source.evidence });
      }
    } catch (error) {
      reportError = error;
      await evidence.event('round-report-incomplete', { name, market, ...failure(error) });
    }
  }

  await waitForSlot(reportBy, 'finalized');
  const closing = await submission.close(market, feePayer, () => sessions.relayer.close({ market }));
  if (reportError) throw reportError;
  const expect = publish ? source.verdict : 'zero-report-refund';
  const entry = { market, expect, terms, yesWallet, noWallet, yesStake, noStake, reports, rematchOf,
    opening: { signature: opening.signature, feePayer: yesWallet }, closing: { signature: closing.signature, feePayer } };
  // Retain inputs for independent verification even if reopening the hosted desk fails.
  await evidence.addMarket(entry);
  const snapshot = await observe(async () => {
    const result = await sessions[no].verify({ market, terms, evidence: source?.evidence, reopen: true });
    assert.ok(BigInt(result.finalizedSlot) >= closing.slot, 'The hosted proof observation predates the finalized close.');
    assert.equal(result.record.status, publish ? `paid-${expect}` : 'refunded-no-quorum');
    return result;
  });
  assert.equal(snapshot.record.reports.length, reports.length);
  assert.equal(snapshot.checks.terms, 'matched');
  assert.equal(snapshot.checks.evidence, publish ? 'matched' : 'no-quorum');
  assert.equal(snapshot.checks.complete, true);
  const bundle = snapshot.bundle;
  assert.deepEqual(Object.keys(bundle).sort(), ['account', 'evidence', 'finalizedSlot', 'format', 'market', 'program', 'terms']);
  // Persist the proof downloaded from the hosted desk, limited to the Solana account response schema.
  const { data, executable, lamports, owner, rentEpoch, space } = bundle.account;
  await evidence.save(`proof-${market}.json`, { ...bundle, account: { data, executable, lamports, owner, rentEpoch, space } });
  await evidence.event('round-proof-reopened-in-hosted-desk', { name, market, expect, finalizedClosingSlot: closing.slot,
    hosted: hostedLocation(snapshot.hosted), status: snapshot.record.status });
  if (expireOriginalInvite) {
    const originalStillAbsentSlot = await waitForExpiredFunding(rpc, retirement.candidate, { deadline: Date.now() + 45_000 });
    assert.ok(originalStillAbsentSlot >= closing.slot, 'The original invite readback predates replacement settlement.');
    await evidence.event('original-invite-absent-after-replacement-close', { name, ...retirement.candidate,
      replacementMarket: market, originalStillAbsentSlot });
  }
  return entry;
}

function verifyFundingAcknowledgementLoss(progress, verified) {
  const events = progress.events;
  const select = (step, action) => events.filter(event => event.step === step && (action === undefined || event.action === action));
  assert.equal(select('round-start').length, 1);
  assert.equal(select('round-offer').length, 1);
  assert.equal(select('replace-expired-offer-once').length, 0);
  assert.equal(verified.markets.length, 1);
  const [market] = verified.markets;
  const [offer] = select('round-offer');
  const [signed] = select('hosted-signed', 'fund');
  const [responseLost] = select('hosted-response-unknown', 'fund');
  const [finalizedFunding] = select('hosted-finalized', 'fund');
  for (const step of ['hosted-signed', 'hosted-response-unknown', 'hosted-finalized']) assert.equal(select(step, 'fund').length, 1);
  assert.equal(offer.attempt, 1);
  for (const event of [offer, signed, responseLost, finalizedFunding]) assert.equal(event.market, market.market);
  assert.equal(responseLost.wallet, signed.wallet);
  assert.equal(signed.wallet, market.wallets.no);
  assert.equal(signed.signature, market.opening.signature);
  assert.equal(finalizedFunding.signature, market.opening.signature);
  assert.equal(finalizedFunding.slot, market.opening.slot);

  const route = select('hosted-send-result', 'fund');
  assert.deepEqual(route.map(event => event.status), ['forwarding', 'rpc-response', 'acknowledgement-dropped']);
  assert.ok(route.every(event => event.market === market.market && event.signature === market.opening.signature));
  assert.equal(route[1].httpStatus, 200);
  assert.equal(route[1].returnedExpectedSignature, true);
  assert.ok(events.indexOf(route[1]) < events.indexOf(responseLost) && events.indexOf(responseLost) < events.indexOf(finalizedFunding));

  assert.equal(market.status, 'refunded-no-quorum');
  assert.deepEqual([market.accountingLamports.paidYes, market.accountingLamports.paidNo, market.accountingLamports.platformFee],
    [market.stakes.yes, market.stakes.no, 0n]);
  return { status: 'verified', market: market.market, upstreamFundingRequests: 1,
    replacementOffers: 0, originalSignature: market.opening.signature, finalizedOpeningSlot: market.opening.slot,
    closingSignature: market.closing.signature, finalizedClosingSlot: market.closing.slot,
    networkFeeLamports: market.opening.networkFeeLamports + market.closing.networkFeeLamports,
    ...market.accountingLamports };
}

async function run(directory, mode) {
  const expiredInviteTest = mode === 'devnet-expired-invite';
  const acknowledgementTest = mode === 'devnet-lost-funding-ack';
  const fundingSource = process.env.AURA_PILOT_FUNDING;
  assert.equal(process.env.GITHUB_ACTIONS, 'true', 'Use the approved one-off GitHub Actions workflow.');
  assert.equal(process.env.AURA_HOSTED_PILOT, mode, 'The selected pilot requires its explicit devnet opt-in.');
  assert.ok(fundingSource === 'foundra-devnet-faucet' || (acknowledgementTest && fundingSource === 'solana-devnet-airdrop'),
    'Explicit opt-in for the selected devnet funding source is required.');
  const evidence = await createEvidence(directory);
  const pilotRoles = expiredInviteTest || acknowledgementTest ? roles.filter(role => role !== 'b1' && role !== 'b2') : roles;
  let browser;
  const sessions = {};
  const offerStages = new Map();
  let step = 'preflight';
  try {
    await evidence.event('preflight-start');
    const deployment = await verifyDeployment(rpc);
    const [{ chromium }, { openHostedSession, preflightHosted }] = await Promise.all([import('playwright'), import('./aura-hosted-browser.mjs')]);
    browser = await chromium.launch({ headless: true });
    const hostedPreflight = await preflightHosted({ browser, rpc });
    await evidence.event('preflight-verified', { deployment, hosted: hostedLocation(hostedPreflight.hosted), finalizedSlot: hostedPreflight.finalizedSlot });

    step = 'wallet-setup';
    const wallets = Object.fromEntries(await Promise.all(pilotRoles.map(async role => [role, await sdk.generateKeyPairSigner()])));
    const addresses = Object.fromEntries(pilotRoles.map(role => [role, wallets[role].address]));
    assert.equal(new Set(Object.values(addresses)).size, pilotRoles.length);
    const traders = pilotRoles.filter(role => /^[ab][12]$/u.test(role)).map(role => addresses[role]);
    const submission = createSubmissionTracker(evidence);
    await evidence.event('ephemeral-wallets-created', { addresses });
    for (const role of pilotRoles.filter(role => role !== 'p3' && !(acknowledgementTest && role.startsWith('p')))) {
      const kind = role === 'relayer' ? 'relayer' : role.startsWith('p') ? 'publisher' : 'trader';
      const maxRoleDebitLamports = kind === 'trader' ? traderBudget : kind === 'publisher' ? publisherBudget : 3n * maxFeeLamports;
      sessions[role] = await openHostedSession({ browser, signer: wallets[role], kind, rpc, onSigned: submission.onSigned,
        onOfferStage: stage => offerStages.set(role, stage),
        onSendStatus: details => evidence.event('hosted-send-result', details),
        policy: { traders, publishers: [addresses.p1, addresses.p2, addresses.p3],
          relayer: addresses.relayer, maxStakeLamports: 100_000n, maxRentLamports, maxFeeLamports, maxRoleDebitLamports } });
    }

    step = 'devnet-wallet-funding';
    await provision(wallets, evidence, { expiredInviteTest, acknowledgementTest, fundingSource });
    if (expiredInviteTest) {
      step = 'expired-invite-replacement';
      await runRound({ name: 'expired-invite-replacement', yes: 'a1', no: 'a2', yesStake: '30000', noStake: '70000', publish: true,
        expireOriginalInvite: true }, sessions, wallets, submission, evidence);
    } else if (acknowledgementTest) {
      step = 'funding-acknowledgement-loss';
      await runRound({ name: 'funding-acknowledgement-loss', yes: 'a1', no: 'a2', yesStake: '30000', noStake: '70000', publish: false,
        dropFundingAcknowledgement: true }, sessions, wallets, submission, evidence);
    } else {
      step = 'initial-rounds';
      // Fund each pair in sequence to preserve the invite's blockhash, then settle concurrently.
      const [payout, refund] = await Promise.allSettled([
        runRound({ name: 'pair-a-payout', yes: 'a1', no: 'a2', yesStake: '30000', noStake: '70000', publish: true },
          sessions, wallets, submission, evidence),
        runRound({ name: 'pair-b-timeout-refund', yes: 'b1', no: 'b2', yesStake: '30000', noStake: '70000', publish: false },
          sessions, wallets, submission, evidence),
      ]);
      for (const [name, role, result] of [['pair-a-payout', 'a1', payout], ['pair-b-timeout-refund', 'b1', refund]]) {
        if (result.status === 'rejected') {
          await evidence.event('round-incomplete', { name, offerStage: offerStages.get(role), ...failure(result.reason) });
        }
      }
      assert.ok(payout.status === 'fulfilled' && refund.status === 'fulfilled', 'The initial rounds did not both complete.');

      step = 'rematch';
      await runRound({ name: 'pair-a-scripted-rematch', yes: 'a2', no: 'a1', yesStake: '30000', noStake: '70000',
        minimumTransactions: 100_000, publish: true, rematchOf: payout.value.market }, sessions, wallets, submission, evidence);
    }
    step = 'independent-finalized-verification';
    const verified = await verifyPilot(rpc, evidence.manifest);
    if (expiredInviteTest) assert.equal(verified.markets.length, 1, 'This pilot must settle exactly one replacement.');
    await evidence.save('verified.json', { status: 'verified', ...verified });
    if (acknowledgementTest) {
      step = 'funding-acknowledgement-proof';
      const proof = verifyFundingAcknowledgementLoss(evidence.progress, verified);
      await evidence.save('acknowledgement-loss.json', proof);
      await evidence.event('acknowledgement-loss-verified', proof);
    }
    await evidence.event('pilot-verified', { markets: evidence.manifest.markets.map(entry => entry.market) });
  } catch (error) {
    await evidence.event('pilot-incomplete', { failedStep: step, ...failure(error) });
    process.exitCode = 1;
  } finally {
    await Promise.allSettled(Object.values(sessions).map(session => session.finish()));
    await browser?.close();
  }
}

if (import.meta.main) {
  const [argument, ...extra] = process.argv.slice(2);
  const directory = resolve(process.env.AURA_PILOT_OUTPUT ?? 'aura-pilot-evidence');
  assert.equal(extra.length, 0, 'Expected at most one pilot mode.');
  if (argument === '--verify-existing') {
    const manifest = JSON.parse(await readFile(join(directory, 'manifest.json'), 'utf8'));
    console.log(stringify(await verifyPilot(rpc, manifest)));
  } else {
    const mode = argument === undefined ? 'devnet-synthetic' :
      { '--expired-invite': 'devnet-expired-invite', '--lost-funding-ack': 'devnet-lost-funding-ack' }[argument];
    assert.ok(mode, 'Expected no arguments, --expired-invite, or --lost-funding-ack.');
    await run(directory, mode);
  }
}
