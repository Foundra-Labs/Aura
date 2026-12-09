import assert from 'node:assert/strict';
import { address } from '@solana/kit';
import { chromium } from 'playwright';
import { openHostedSession, preflightHosted } from './aura-hosted-browser.mjs';
import { createPacedDevnetRpc } from './aura-hosted-devnet-rpc.mjs';

const sourceRun = 48425717297;
const distributionSlot = 531340964n;
const rpc = createPacedDevnetRpc();
const pairs = [
  ['J1mD8vGcEah4kPC8DnpWkamTys3Hs4LToMQd47x4c4ir', 'VHqZq1pKobn8A9NFCCpixtzC4kPqAR231hrTD2H7AiL'],
  ['6Nj4cfuVVdZnMBm4q9mbfa27a3cuxKbNBJEHiAMmMhCc', '92ou1ecdSbEARED4UKFSBXUqfB9uRBHEvFgK6Lui57tR'],
].map(pair => pair.map(address));
const publishers = [
  '4z32eNTcNJzFYQqbPgwMzJH24rt9NzQUtjTE9FN9ErJ8', 'ApAAu2dUUQxjMUiAHstXD7RSq8fvJnY97M5jzg4vg5nX',
  'FkugKt7sNrSJkM9qSVY2fhHpm6knzmhPDsQg7G48fkAG',
].map(address);
const relayer = address('8ripdUsD16enmcy2VjkeN3agtDJaUh9ntbBxj73wnTFc');
const policy = { traders: pairs.flat(), publishers, relayer, maxStakeLamports: 100_000n,
  maxRentLamports: 2_850_000n, maxFeeLamports: 20_000n, maxRoleDebitLamports: 4_000_000n };

function summarize(error) {
  const known = [
    ['bytes', 'The transaction differs from the independently assembled Aura action.'],
    ['wire', 'Noncanonical wallet transaction.'],
    ['address-or-terms', 'The invite address does not bind the approved terms.'],
    ['publisher-order', 'Hosted offer changed the publisher order.'],
    ['deadline-scope', 'Hosted offer changed the approved deadline scope.'],
    ['blockhash-expired', 'The transaction blockhash is no longer valid.'],
    ['fee-changed', 'The independently observed fee differs from the funding quote.'],
    ['rent-changed', 'The independently observed escrow deposit differs from the funding quote.'],
    ['frame', 'A signing request did not originate from the official hosted market page.'],
    ['quote-changed', 'The funding costs changed. Review the updated quote before signing.'],
    ['result-account', 'Another account occupies this market address.'],
    ['amount-type', 'Expected an exact decimal lamport or slot amount.'],
    ['statement', 'Expected a supported committed Solana activity rule.'],
    ['public-rpc-busy', 'The public devnet RPC is busy. Try again shortly.'],
    ['browser-network', 'Failed to fetch'],
    ['stake-type', 'must be an unsigned'],
  ];
  const browserHttpStatus = /Devnet returned HTTP (\d{3})\./u.exec(error?.message ?? '')?.[1];
  const httpStatus = error?.context?.statusCode ?? (browserHttpStatus === undefined ? undefined : Number(browserHttpStatus));
  return {
    cause: known.find(([, message]) => error?.message?.includes(message))?.[0] ?? 'unclassified',
    ...(Number.isSafeInteger(error?.context?.__code) ? { rpcCode: error.context.__code } : {}),
    ...(Number.isInteger(httpStatus) ? { httpStatus } : {}),
  };
}

const browser = await chromium.launch({ headless: true });
try {
  const preflight = await preflightHosted({ browser, rpc });
  assert.ok(BigInt(preflight.finalizedSlot) >= distributionSlot);
  const readback = await Promise.all(pairs.flat().map(async wallet => {
    const recent = await rpc.getSignaturesForAddress(wallet, {
      commitment: 'finalized', minContextSlot: distributionSlot, limit: 10,
    }).send({ abortSignal: AbortSignal.timeout(15_000) });
    return { wallet, afterDistribution: recent.filter(tx => tx.slot > distributionSlot).map(tx => tx.signature) };
  }));
  console.log(JSON.stringify({ event: 'no-market-signature-check', sourceRun, readback }));
  const results = await Promise.all(pairs.map(async ([yes, no]) => {
    let reachedSigner = false;
    let stage = 'open-session';
    const signer = { address: yes, signTransactions: async () => {
      reachedSigner = true;
      throw new Error('Read-only pilot probe stopped at the signer boundary.');
    } };
    const session = await openHostedSession({ browser, signer, kind: 'trader', policy, rpc,
      onOfferStage: next => { stage = next; } });
    try {
      await assert.rejects(async () => {
        try {
          await session.createOffer({ invitee: no, publishers, yesStake: '30000', noStake: '70000',
            minimumTransactions: 1, acceptSlots: 375, observeSlots: 60, reportSlots: 720 });
        } catch (error) {
          const outcome = reachedSigner ? { cause: 'signer-deliberately-disabled' } : summarize(error);
          console.log(JSON.stringify({ event: 'read-only-offer-probe', sourceRun, yes, stage, reachedSigner, ...outcome }));
          throw error;
        }
      });
      return reachedSigner;
    } finally {
      await session.finish();
    }
  }));
  if (results.some(reachedSigner => !reachedSigner)) process.exitCode = 1;
} finally {
  await browser.close();
}
