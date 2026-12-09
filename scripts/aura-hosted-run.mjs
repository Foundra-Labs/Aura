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

const devnet = 'https://api.devnet.solana.com';
const quickstartFaucet = 'https://solana.com/api/devnet-airdrop';
const hostedOrigin = 'https://markets.foundraaura.com';
const hostedPath = '/markets/';
const manifestFormat = 'foundra-aura/devnet-pilot-audit/v1';
const faucetLamports = 20_000_000n;
const traderBudget = 4_000_000n;
const publisherBudget = 1_000_000n;
const maxRentLamports = 2_850_000n;
const maxFeeLamports = 20_000n;
// Use explicit devnet deadlines with time for the full 64-slot window and two finalized reports.
const pilotDeadlines = { acceptSlots: 225, observeSlots: 60, reportSlots: 720 };
const deadline = Date.now() + 30 * 60_000;
const roles = ['a1', 'a2', 'b1', 'b2', 'p1', 'p2', 'p3', 'relayer'];

const stringify = value => JSON.stringify(value, (_, field) => typeof field === 'bigint' ? String(field) : field, 2) + '\n';
const timeout = () => ({ abortSignal: AbortSignal.timeout(15_000) });
const rpc = sdk.createSolanaRpc(devnet);
const codec = createAuraProofMarketCodec(sdk);

function failure(error) {
  // Do not log Playwright errors, invite URLs, browser state, or signed wire transactions.
  const type = ['AbortError', 'AssertionError', 'SolanaError', 'TimeoutError', 'TypeError'].includes(error?.name) ? error.name : 'Error';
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

async function observe(read, until = Date.now() + 45_000) {
  while (true) {
    try {
      return await read();
    } catch (error) {
      if (Date.now() + 2_000 >= until) throw error;
      await delay(2_000);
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

async function finalized(signature, expiresAt) {
  const until = Date.now() + 150_000;
  const id = sdk.signature(signature);
  while (Date.now() < until) {
    const { value: [status] } = await observe(
      () => rpc.getSignatureStatuses([id], { searchTransactionHistory: true }).send(timeout()), until,
    );
    if (status?.confirmationStatus === 'finalized') {
      assert.equal(status.err, null, 'The finalized transaction failed.');
      return status.slot;
    }
    if (!status && expiresAt !== undefined) {
      const height = await observe(() => rpc.getBlockHeight({ commitment: 'finalized' }).send(timeout()), until);
      if (height > expiresAt) {
        const { value: [lastStatus] } = await observe(
          () => rpc.getSignatureStatuses([id], { searchTransactionHistory: true }).send(timeout()), until,
        );
        if (lastStatus?.confirmationStatus === 'finalized') {
          assert.equal(lastStatus.err, null, 'The finalized transaction failed.');
          return lastStatus.slot;
        }
        if (!lastStatus) throw new Error('The blockhash expired without an observed transaction.');
      }
    }
    await delay(4_000);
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

  return { event, save, addMarket, manifest };
}

async function provision(wallets, evidence) {
  const relayer = wallets.relayer;
  const [rent, walletFloor] = await Promise.all([BigInt(AURA_PROOF_MARKET_SIZE), 0n].map(size => observe(
    () => rpc.getMinimumBalanceForRentExemption(size, { commitment: 'finalized' }).send(timeout()),
  )));
  assert.ok(rent <= maxRentLamports && traderBudget >= walletFloor + rent + 200_000n + maxFeeLamports,
    'The quoted rent exceeds the pilot budget.');
  const destinations = roles.filter(role => role !== 'relayer').map(role => ({
    wallet: wallets[role].address,
    amount: role.startsWith('p') ? publisherBudget : traderBudget,
  }));
  const total = destinations.reduce((sum, destination) => sum + destination.amount, 0n);
  assert.ok(publisherBudget >= walletFloor + 2n * maxFeeLamports && total + walletFloor + 4n * maxFeeLamports <= faucetLamports,
    'Faucet cap does not cover rent-exempt wallets and fees.');

  const faucetHead = await fetch(quickstartFaucet, {
    method: 'HEAD', redirect: 'error', credentials: 'omit', signal: AbortSignal.timeout(12_000),
  });
  const retryAfter = faucetHead.headers.get('retry-after');
  const retryAfterSeconds = /^\d+$/u.test(retryAfter ?? '') ? Number(retryAfter) :
    Math.max(0, Math.ceil((Date.parse(retryAfter) - Date.now()) / 1000));
  await evidence.event('faucet-host-preflight', { url: quickstartFaucet, httpStatus: faucetHead.status,
    ...(Number.isSafeInteger(retryAfterSeconds) ? { retryAfterSeconds } : {}),
    ...(faucetHead.headers.get('x-vercel-mitigated') === 'challenge' ? { browserVerificationRequired: true } : {}),
  });
  assert.ok([200, 204, 405].includes(faucetHead.status), 'The official faucet failed its read-only host preflight.');
  const [{ value: before }, history] = await Promise.all([
    rpc.getBalance(relayer.address, { commitment: 'finalized' }).send(timeout()),
    rpc.getSignaturesForAddress(relayer.address, { commitment: 'finalized', limit: 1 }).send(timeout()),
  ]);
  assert.ok(before === 0n && history.length === 0, 'The test faucet recipient must be a fresh devnet wallet.');
  await evidence.event('faucet-request', { url: quickstartFaucet, relayer: relayer.address, amountLamports: faucetLamports, quotedRentLamports: rent,
    walletRentExemptionLamports: walletFloor });
  // A single explicit request. A disconnection with no returned id is reported as unknown, never retried.
  const response = await fetch(quickstartFaucet, {
    method: 'POST', headers: { 'Content-Type': 'application/json' }, body: JSON.stringify({ address: relayer.address }),
    redirect: 'error', credentials: 'omit', signal: AbortSignal.timeout(50_000),
  });
  await evidence.event('faucet-http-response', { httpStatus: response.status });
  assert.ok(response.ok && response.headers.get('content-type')?.split(';')[0].trim() === 'application/json',
    'The official faucet did not return a successful JSON response.');
  const result = await response.json();
  assert.equal(typeof result?.signature, 'string', 'The official faucet response is missing a signature.');
  const faucetSignature = sdk.signature(result.signature);
  await evidence.event('faucet-signature', { signature: faucetSignature });
  const fundingSlot = await finalized(faucetSignature);
  const [credit, { value: faucetBalance }] = await Promise.all([
    observe(async () => {
      const transaction = await rpc.getTransaction(faucetSignature, {
        commitment: 'finalized', maxSupportedTransactionVersion: 0, encoding: 'json',
      }).send(timeout());
      assert.ok(transaction, 'The finalized devnet faucet transaction is still unavailable.');
      return transaction;
    }),
    observe(() => rpc.getBalance(relayer.address, { commitment: 'finalized', minContextSlot: fundingSlot }).send(timeout())),
  ]);
  const recipientIndex = credit.transaction.message.accountKeys.indexOf(relayer.address);
  assert.ok(recipientIndex >= 0 && credit.slot === fundingSlot && credit.transaction.signatures[0] === faucetSignature &&
    credit.meta?.err === null &&
    credit.meta.preBalances[recipientIndex] === 0n && credit.meta.postBalances[recipientIndex] === faucetLamports,
    'The finalized devnet transaction does not match the expected synthetic funding.');
  assert.equal(faucetBalance, faucetLamports, 'The ephemeral relayer did not receive the exact faucet balance.');
  await evidence.event('faucet-finalized', { signature: faucetSignature, slot: fundingSlot, amountLamports: faucetBalance });

  const { value: lifetime } = await observe(() => rpc.getLatestBlockhash({ commitment: 'confirmed' }).send(timeout()));
  const message = sdk.pipe(
    sdk.createTransactionMessage({ version: 0 }),
    value => sdk.setTransactionMessageFeePayerSigner(relayer, value),
    value => sdk.setTransactionMessageLifetimeUsingBlockhash(lifetime, value),
    value => sdk.appendTransactionMessageInstructions(destinations.map(({ wallet, amount }) => getTransferSolInstruction({
      source: relayer, destination: wallet, amount,
    })), value),
  );
  const compiled = sdk.compileTransaction(message);
  const encodedMessage = sdk.getBase64Decoder().decode(compiled.messageBytes);
  const { value: fee } = await rpc.getFeeForMessage(encodedMessage, { commitment: 'confirmed' }).send(timeout());
  assert.ok(fee !== null && fee <= maxFeeLamports, 'Transfer fee exceeds the devnet fee cap.');
  const transaction = await sdk.signTransactionMessageWithSigners(message);
  const signature = sdk.getSignatureFromTransaction(transaction);
  await evidence.event('distribution-signed', { signature, feeLamports: fee, destinations, expiresAtBlockHeight: lifetime.lastValidBlockHeight });
  try {
    const returned = await rpc.sendTransaction(sdk.getBase64EncodedWireTransaction(transaction), {
      encoding: 'base64', skipPreflight: false, preflightCommitment: 'confirmed', maxRetries: 2n,
    }).send(timeout());
    assert.equal(returned, signature, 'The RPC returned a different transfer signature.');
  } catch (error) {
    await evidence.event('distribution-response-unknown', { signature, ...failure(error) });
  }
  const distributionSlot = await finalized(signature, lifetime.lastValidBlockHeight);
  const balances = await observe(() => rpc.getMultipleAccounts(roles.map(role => wallets[role].address), {
    commitment: 'finalized', encoding: 'base64', minContextSlot: distributionSlot,
  }).send(timeout()));
  for (const [index, destination] of destinations.entries()) assert.equal(balances.value[index]?.lamports, destination.amount);
  assert.equal(balances.value.at(-1)?.lamports, faucetLamports - total - fee);
  await evidence.event('distribution-finalized', { signature, slot: distributionSlot });
}

function createSubmissionTracker(evidence) {
  const signed = new Map();
  const key = (action, market, wallet) => [action, market, wallet].join(':');
  let relayerQueue = Promise.resolve();

  async function onSigned({ action, market, signature, wallet, feeLamports, expiresAtBlockHeight }) {
    assert.ok(['approve', 'fund', 'report', 'close'].includes(action));
    sdk.address(market);
    sdk.address(wallet);
    const actorAction = key(action, market, wallet);
    assert.ok(!signed.has(actorAction), 'A hosted transaction has already been signed for this actor and market action.');
    const candidate = { signature: sdk.signature(signature),
      expiresAtBlockHeight: expiresAtBlockHeight === undefined ? undefined : BigInt(expiresAtBlockHeight) };
    signed.set(actorAction, candidate);
    await evidence.event('hosted-signed', { action, market, wallet, signature, feeLamports, expiresAtBlockHeight });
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
    const slot = await finalized(candidate.signature, candidate.expiresAtBlockHeight);
    await evidence.event('hosted-finalized', { action, market, wallet, signature: candidate.signature, slot });
    return { response, signature: candidate.signature, slot };
  }

  function close(market, wallet, useHosted) {
    const current = relayerQueue.then(() => submit('close', market, wallet, useHosted));
    relayerQueue = current.catch(() => {});
    return current;
  }

  return { onSigned, submit, close };
}

async function runRound(definition, sessions, wallets, submission, evidence) {
  const { name, yes, no, yesStake, noStake, publish, rematchOf, minimumTransactions = 1 } = definition;
  const yesWallet = wallets[yes].address;
  const noWallet = wallets[no].address;
  const feePayer = wallets.relayer.address;
  const publishers = [wallets.p1.address, wallets.p2.address, wallets.p3.address];
  await evidence.event('round-start', { name, yesWallet, noWallet, yesStake, noStake, minimumTransactions, rematchOf });
  const offer = await sessions[yes].createOffer({
    invitee: noWallet, publishers, yesStake, noStake, minimumTransactions, ...pilotDeadlines,
  });
  const { market, terms } = offer;
  assert.ok(!rematchOf || rematchOf !== market, 'Rematch did not create a fresh market.');
  await evidence.event('round-offer', { name, market, terms, acceptBy: offer.acceptBy, cutoff: offer.cutoff, reportBy: offer.reportBy,
    yesWallet, noWallet, yesStake, noStake, publishers, fundingRentLamports: offer.rent, fundingFeeLamports: offer.fee, rematchOf });
  const opening = await submission.submit('fund', market, noWallet, () => sessions[no].accept(offer.invite));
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
  const snapshot = await sessions[no].verify({ market, terms, evidence: source?.evidence, reopen: true });
  assert.equal(snapshot.record.status, publish ? `paid-${expect}` : 'refunded-no-quorum');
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
  return entry;
}

async function run(directory) {
  assert.equal(process.env.GITHUB_ACTIONS, 'true', 'Use the approved one-off GitHub Actions workflow.');
  assert.equal(process.env.AURA_HOSTED_PILOT, 'devnet-synthetic', 'Explicit synthetic devnet opt-in is required.');
  assert.equal(process.env.AURA_PILOT_FUNDING, 'solana-official-quickstart', 'Explicit opt-in for the official faucet is required.');
  const evidence = await createEvidence(directory);
  let browser;
  const sessions = {};
  let step = 'preflight';
  try {
    await evidence.event('preflight-start');
    const deployment = await verifyDeployment(rpc);
    const [{ chromium }, { openHostedSession, preflightHosted }] = await Promise.all([import('playwright'), import('./aura-hosted-browser.mjs')]);
    browser = await chromium.launch({ headless: true });
    const hostedPreflight = await preflightHosted({ browser, rpc });
    await evidence.event('preflight-verified', { deployment, hosted: hostedLocation(hostedPreflight.hosted), finalizedSlot: hostedPreflight.finalizedSlot });

    step = 'wallet-setup';
    const wallets = Object.fromEntries(await Promise.all(roles.map(async role => [role, await sdk.generateKeyPairSigner()])));
    const addresses = Object.fromEntries(roles.map(role => [role, wallets[role].address]));
    assert.equal(new Set(Object.values(addresses)).size, roles.length);
    const submission = createSubmissionTracker(evidence);
    await evidence.event('ephemeral-wallets-created', { addresses });
    for (const role of roles.filter(role => role !== 'p3')) {
      const kind = role === 'relayer' ? 'relayer' : role.startsWith('p') ? 'publisher' : 'trader';
      const maxRoleDebitLamports = kind === 'trader' ? traderBudget : kind === 'publisher' ? publisherBudget : 3n * maxFeeLamports;
      sessions[role] = await openHostedSession({ browser, signer: wallets[role], kind, rpc, onSigned: submission.onSigned,
        policy: { traders: [addresses.a1, addresses.a2, addresses.b1, addresses.b2], publishers: [addresses.p1, addresses.p2, addresses.p3],
          relayer: addresses.relayer, maxStakeLamports: 100_000n, maxRentLamports, maxFeeLamports, maxRoleDebitLamports } });
    }

    step = 'devnet-wallet-funding';
    await provision(wallets, evidence);
    step = 'initial-rounds';
    // Independent pairs fund in parallel, then share one serialized closing wallet.
    const [payout, refund] = await Promise.allSettled([
      runRound({ name: 'pair-a-payout', yes: 'a1', no: 'a2', yesStake: '30000', noStake: '70000', publish: true },
        sessions, wallets, submission, evidence),
      runRound({ name: 'pair-b-timeout-refund', yes: 'b1', no: 'b2', yesStake: '30000', noStake: '70000', publish: false },
        sessions, wallets, submission, evidence),
    ]);
    assert.ok(payout.status === 'fulfilled' && refund.status === 'fulfilled', 'The initial rounds did not both complete.');

    step = 'rematch';
    await runRound({ name: 'pair-a-scripted-rematch', yes: 'a2', no: 'a1', yesStake: '30000', noStake: '70000',
      minimumTransactions: 100_000, publish: true, rematchOf: payout.value.market }, sessions, wallets, submission, evidence);
    step = 'independent-finalized-verification';
    const verified = await verifyPilot(rpc, evidence.manifest);
    await evidence.save('verified.json', { status: 'verified', ...verified });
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
  assert.equal(extra.length, 0, 'Expected no arguments or --verify-existing.');
  if (argument === '--verify-existing') {
    const manifest = JSON.parse(await readFile(join(directory, 'manifest.json'), 'utf8'));
    console.log(stringify(await verifyPilot(rpc, manifest)));
  } else {
    assert.equal(argument, undefined, 'Expected no arguments or --verify-existing.');
    await run(directory);
  }
}
