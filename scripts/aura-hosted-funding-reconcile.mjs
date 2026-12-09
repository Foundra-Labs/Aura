import assert from 'node:assert/strict';
import { createHash } from 'node:crypto';
import * as sdk from '@solana/kit';
import { AURA_PROOF_MARKET_SIZE, createAuraProofMarketCodec } from '../aura-proof-market-codec.mjs';
import { marketTerms, templates } from '../pilot/aura-market-catalog.js';
import { PROOF_MARKET_PROGRAM } from '../pilot/aura-market-deployment.js';
import { verifyDeployment } from './aura-hosted-audit.mjs';
import { createPacedDevnetRpc } from './aura-hosted-devnet-rpc.mjs';

const system = '11111111111111111111111111111111';
const candidates = [
  {
    name: 'a',
    market: '63eUMBsEtCwzAXeyqRuP9362g1udchHg6MXS2pBGnnaY',
    signature: '4JkupSU9MYzAjmbe7gH2AfnwD5JtJUiHEAiF2gbQfVp8L6jGurLT9Gok3XrBaB9LXnXDJHGWrNozRA1RifHAaDWD',
    expiresAtBlockHeight: 518379994n,
    yesWallet: '3FbjytrKribawb5C2hSKGnM65EKj3gKuYJUQZZ496GNP',
    noWallet: '9f1Hp2p3KCrF7jYDiNLosepe6EC3sHkeovLg1WoUqmRL',
  },
  {
    name: 'b',
    market: 'J2fAdb7xQdWWcNBFNrV1LySRoFNyBLpAMCgZJQTdASf2',
    signature: '5kdtxZyyXukeotHR6Rax2SDrBxqxAfazeWfjaWDps28bt5njbvQG6SXLwLQSrtDi9gZfigpNnNAMd1Vgqfs2ADhG',
    expiresAtBlockHeight: 518379996n,
    yesWallet: 'Efy53go1pUXhzgi1VgScfynHTcciZNUoMBUxTxbdeHvN',
    noWallet: '5T1y3uWEB8aeFQxDBuHAVV8GYuRsDXGZsrNrWGvBySqW',
  },
];
const publishers = [
  '6oXCUcSYst3c1ABESwnGtkc3gYMUjwZFWQEAUAbpnnMB',
  'AzHfSagmC3it4u2sLQJmMR1UvS62FTJ2Qecnv2MVhPo1',
  '8wah83Gf98VMRHayCaf2AMu8V168p1PFJoneah4W2VV',
];
const terms = marketTerms(templates[0], '', '1');
const codec = createAuraProofMarketCodec(sdk);
const confirmed = { commitment: 'confirmed' };
const finalized = { commitment: 'finalized' };
const timeout = () => ({ abortSignal: AbortSignal.timeout(15_000) });
const stringify = value => JSON.stringify(value, (_, field) => typeof field === 'bigint' ? String(field) : field, 2);

function publicError(error) {
  const { __code: rpcCode, statusCode: httpStatus } = error?.context ?? {};
  return Number.isSafeInteger(rpcCode) ? { rpcCode,
    ...(Number.isInteger(httpStatus) && httpStatus >= 400 && httpStatus <= 599 ? { httpStatus } : {}),
  } : { error: 'read-failed' };
}

function transactionError(error) {
  if (error === null) return null;
  if (typeof error === 'string' && ['AccountInUse', 'AccountNotFound', 'AlreadyProcessed', 'BlockhashNotFound',
    'InsufficientFundsForFee', 'InvalidAccountForFee', 'InvalidProgramForExecution', 'SignatureFailure',
    'ProgramAccountNotFound', 'SanitizeFailure', 'UnsupportedVersion'].includes(error)) return { code: error };
  const instruction = error?.InstructionError;
  if (Array.isArray(instruction) && instruction.length === 2 &&
    (Number.isInteger(instruction[0]) || typeof instruction[0] === 'bigint')) {
    const custom = instruction[1]?.Custom;
    if ((typeof custom === 'number' || typeof custom === 'bigint') && custom >= 0 && custom <= 0xffffffff) {
      return { code: 'InstructionError', instruction: instruction[0], custom };
    }
    const code = ['ComputationalBudgetExceeded', 'InvalidArgument', 'InvalidAccountData', 'InvalidInstructionData',
      'MissingRequiredSignature', 'InsufficientFunds', 'IllegalOwner', 'AccountAlreadyInitialized', 'AccountNotRentExempt',
      'ProgramFailedToComplete'].includes(instruction[1]) ? instruction[1] : 'other';
    return { code: 'InstructionError', instruction: instruction[0], reason: code };
  }
  return { code: error?.InsufficientFundsForRent ? 'InsufficientFundsForRent' : 'other' };
}

async function reconcile(rpc, candidate, status, marketAccount, anchor) {
  const signature = sdk.signature(candidate.signature);
  const market = sdk.address(candidate.market);
  const [transaction, history] = await Promise.all([
    rpc.getTransaction(signature, { ...finalized, encoding: 'json', maxSupportedTransactionVersion: 0 }).send(timeout()),
    rpc.getSignaturesForAddress(market, { ...finalized, minContextSlot: anchor.absoluteSlot, limit: 10 }).send(timeout()),
  ]);
  if (transaction) assert.equal(transaction.transaction.signatures[0], signature);
  const expired = anchor.blockHeight > candidate.expiresAtBlockHeight;
  const candidateInHistory = history.some(row => row.signature === signature);
  const marketRecord = marketAccount?.owner === PROOF_MARKET_PROGRAM
    ? await codec.readAccount(PROOF_MARKET_PROGRAM, market, marketAccount) : undefined;
  return {
    ...candidate,
    expired,
    status: status ? { confirmationStatus: status.confirmationStatus, slot: status.slot, error: transactionError(status.err) } : null,
    finalizedTransaction: transaction ? { slot: transaction.slot, feeLamports: transaction.meta?.fee,
      error: transactionError(transaction.meta?.err) } : null,
    marketAccount: marketAccount ? { owner: marketAccount.owner, lamports: marketAccount.lamports, status: marketRecord?.status } : null,
    marketHistoryCount: history.length,
    candidateInHistory,
    expiredWithNoObservedLanding: expired && !status && !transaction && !marketAccount && history.length === 0,
  };
}

async function simulate(rpc, candidate, anchor, rent) {
  const yesWallet = sdk.address(candidate.yesWallet);
  const noWallet = sdk.address(candidate.noWallet);
  const accounts = await rpc.getMultipleAccounts([yesWallet, noWallet], {
    ...finalized, encoding: 'base64', minContextSlot: anchor.absoluteSlot,
  }).send(timeout());
  const balances = accounts.value.map(account => account?.lamports ?? 0n);
  assert.ok(accounts.value.every(account => account?.owner === system && !account.executable));
  assert.ok(balances[0] >= rent + 30_000n && balances[1] >= 70_000n, 'The public trader accounts have insufficient observed funds.');
  const [slot, { value: lifetime }] = await Promise.all([
    rpc.getSlot({ ...confirmed, minContextSlot: anchor.absoluteSlot }).send(timeout()),
    rpc.getLatestBlockhash({ ...confirmed, minContextSlot: anchor.absoluteSlot }).send(timeout()),
  ]);
  const market = await codec.prepare({ program: PROOF_MARKET_PROGRAM, yesWallet, noWallet, publishers, termsDocument: terms,
    yesStake: 30_000n, noStake: 70_000n, acceptBy: slot + 375n, cutoff: slot + 435n, reportBy: slot + 1_155n });
  assert.ok(candidates.every(candidate => candidate.market !== market.market));
  const transaction = sdk.compileTransaction(sdk.pipe(
    sdk.createTransactionMessage({ version: 0 }),
    message => sdk.setTransactionMessageFeePayer(yesWallet, message),
    message => sdk.setTransactionMessageLifetimeUsingBlockhash(lifetime, message),
    message => sdk.appendTransactionMessageInstructions([codec.fund(market, rent)], message),
  ));
  assert.deepEqual(Object.keys(transaction.signatures), [yesWallet, noWallet]);
  assert.ok(Object.values(transaction.signatures).every(signature => signature === null));
  const { context, value } = await rpc.simulateTransaction(sdk.getBase64EncodedWireTransaction(transaction), {
    ...confirmed, minContextSlot: anchor.absoluteSlot, encoding: 'base64', sigVerify: false, replaceRecentBlockhash: true,
  }).send(timeout());
  const logs = value.logs ?? [];
  return {
    name: candidate.name, market: market.market, commitment: 'confirmed', slot: context.slot,
    yesWalletLamports: balances[0], noWalletLamports: balances[1], rentLamports: rent,
    error: transactionError(value.err), unitsConsumed: value.unitsConsumed, feeLamports: value.fee,
    usedReplacementBlockhash: Boolean(value.replacementBlockhash),
    auraInvoked: logs.includes(`Program ${PROOF_MARKET_PROGRAM} invoke [1]`),
    auraSucceeded: logs.includes(`Program ${PROOF_MARKET_PROGRAM} success`),
  };
}

async function main() {
  const rpc = createPacedDevnetRpc();
  const deployment = await verifyDeployment(rpc);
  const anchor = await rpc.getEpochInfo(finalized).send(timeout());
  const [statuses, accounts] = await Promise.all([
    rpc.getSignatureStatuses(candidates.map(({ signature }) => sdk.signature(signature)), { searchTransactionHistory: true }).send(timeout()),
    rpc.getMultipleAccounts(candidates.map(({ market }) => sdk.address(market)), {
      ...finalized, encoding: 'base64', minContextSlot: anchor.absoluteSlot,
    }).send(timeout()),
  ]);
  assert.ok(statuses.context.slot >= anchor.absoluteSlot && accounts.context.slot >= anchor.absoluteSlot);
  const reconciled = [];
  for (const [index, candidate] of candidates.entries()) {
    reconciled.push(await reconcile(rpc, candidate, statuses.value[index], accounts.value[index], anchor));
  }
  const receipt = { format: 'foundra-aura/devnet-funding-reconciliation/v1', deployment,
    finalizedSlot: anchor.absoluteSlot, finalizedBlockHeight: anchor.blockHeight, candidates: reconciled };
  if (!reconciled.every(result => result.expired)) {
    console.log(stringify({ ...receipt, simulation: { skipped: 'candidate-bounds-not-passed' } }));
    process.exitCode = 1;
    return;
  }

  let rent;
  try {
    rent = await rpc.getMinimumBalanceForRentExemption(BigInt(AURA_PROOF_MARKET_SIZE), confirmed).send(timeout());
  } catch (error) {
    console.log(stringify({ ...receipt, simulation: { unavailable: publicError(error) } }));
    process.exitCode = 1;
    return;
  }
  const simulations = [];
  for (const candidate of candidates) {
    try {
      simulations.push(await simulate(rpc, candidate, anchor, rent));
    } catch (error) {
      simulations.push({ name: candidate.name, unavailable: publicError(error) });
    }
  }
  console.log(stringify({ ...receipt, simulation: { network: 'solana:devnet',
    termsSha256: createHash('sha256').update(terms).digest('hex'), candidates: simulations } }));
  if (simulations.some(result => result.unavailable)) process.exitCode = 1;
}

if (import.meta.main) {
  try {
    await main();
  } catch (error) {
    console.error(JSON.stringify({ status: 'incomplete', ...publicError(error) }));
    process.exitCode = 1;
  }
}
