import assert from 'node:assert/strict';
import { readFileSync, writeFileSync } from 'node:fs';
import { setTimeout as delay } from 'node:timers/promises';
import { getCreateAccountInstruction, getTransferSolInstruction } from '@solana-program/system';
import {
  address, appendTransactionMessageInstructions, createKeyPairSignerFromBytes, createTransactionMessage,
  generateKeyPairSigner, getBase58Encoder, getBase64EncodedWireTransaction, lamports, pipe,
  setTransactionMessageFeePayerSigner, setTransactionMessageLifetimeUsingBlockhash, signature,
  signTransactionMessageWithSigners,
} from '@solana/kit';
import { publishReceiptInstruction, RECEIPT_ACCOUNT_SIZE, verifyReceiptAnchor } from './client.mjs';
import { admitConditionalReceipt, CONDITIONAL_ACCOUNT_SIZE, decodeConditionalAction,
  initializeConditionalAction } from './conditional-client.mjs';
import { OUTCOME, sha256 } from './forecast-client.mjs';
import { connectDevnet } from './forecast-proof.mjs';
import { acceptChallenge, CHALLENGE_SIZE, decodeChallenge, fundChallenge, settleAndPay,
  voidAndRefund } from './settlement-reserve-client.mjs';

const demoReserve = 50_000n;
const commitment = 'confirmed';
export const timeout = () => ({ abortSignal: AbortSignal.timeout(12_000) });
const signerRef = key => ({ address: address(key) });
const messageOf = transaction => transaction.transaction.message;

export async function confirm(rpc, ids, target) {
  for (let attempt = 0; attempt < 45; attempt += 1) {
    const { value } = await rpc.getSignatureStatuses(ids, { searchTransactionHistory: true }).send(timeout());
    for (const status of value) {
      if (status?.err) throw new Error('A demo transaction failed: ' + JSON.stringify(status.err));
    }
    if (value.every(status => status?.confirmationStatus === 'finalized' || status?.confirmationStatus === target)) return value;
    await delay(1000);
  }
  throw new Error('A demo transaction is still pending. Check the signatures in the saved report.');
}

export async function getAccount(rpc, key) {
  const { value } = await rpc.getAccountInfo(address(key), { encoding: 'base64', commitment: 'finalized' }).send(timeout());
  assert.ok(value);
  return { exists: true, programAddress: value.owner, executable: value.executable, lamports: value.lamports,
    data: Buffer.from(value.data[0], 'base64') };
}

export async function finalizedTransaction(rpc, id) {
  const tx = await rpc.getTransaction(signature(id), { commitment: 'finalized', encoding: 'json',
    maxSupportedTransactionVersion: 0 }).send(timeout());
  assert.equal(tx?.meta?.err, null, 'Expected a successful finalized transaction.');
  assert.equal(tx.transaction.signatures[0], id);
  return tx;
}

export function checkInstruction(transaction, expected) {
  const { instructions, accountKeys } = messageOf(transaction);
  const matches = instructions.filter(instruction => accountKeys[Number(instruction.programIdIndex)] === expected.programAddress &&
    instruction.accounts.length === expected.accounts.length &&
    instruction.accounts.every((index, position) => accountKeys[Number(index)] === expected.accounts[position].address) &&
    Buffer.from(getBase58Encoder().encode(instruction.data)).equals(expected.data));
  assert.equal(matches.length, 1, 'Expected one matching program instruction.');
}

export function balances(transaction, key) {
  const index = messageOf(transaction).accountKeys.indexOf(key);
  assert.ok(index >= 0, 'Account was missing from the transaction.');
  return [transaction.meta.preBalances[index], transaction.meta.postBalances[index]];
}

async function verify(rpc, report) {
  assert.equal(report.format, 'foundra-aura/devnet-reserve/v1');
  const { program, verifier, anchor, maker, taker, relayer, paid, refund, receiptText, signatures } = report;
  const [paidAccount, refundAccount, receipt, action, relayTx, paidOpen, refundOpen, accepted, publication] = await Promise.all([
    getAccount(rpc, paid.record), getAccount(rpc, refund.record), getAccount(rpc, paid.receipt), getAccount(rpc, paid.evidence),
    finalizedTransaction(rpc, signatures.relay), finalizedTransaction(rpc, signatures.paidOpen),
    finalizedTransaction(rpc, signatures.refundOpen), finalizedTransaction(rpc, signatures.accepted),
    finalizedTransaction(rpc, signatures.publication),
  ]);
  const yes = decodeChallenge(paidAccount.data);
  const voided = decodeChallenge(refundAccount.data);
  const gate = decodeConditionalAction(action.data);
  const fee = BigInt(report.reserve);
  const rent = BigInt(report.rent);
  const cutoff = BigInt(report.cutoff);
  const acceptBy = BigInt(report.acceptBy);
  const resolveBy = BigInt(report.resolveBy);
  assert.ok(fee > 0n);
  for (const [account, state, market, open] of [[paidAccount, yes, paid, paidOpen], [refundAccount, voided, refund, refundOpen]]) {
    assert.equal(account.programAddress, program);
    assert.equal(state.maker, maker);
    assert.equal(state.taker, taker);
    assert.equal(state.verifier, verifier);
    assert.equal(state.evidence, market.evidence);
    assert.equal(state.cutoff, cutoff);
    assert.equal(state.acceptBy, acceptBy);
    assert.equal(state.resolveBy, resolveBy);
    assert.equal(state.oracleFee, fee);
    assert.equal(state.makerChoice, OUTCOME.yes);
    assert.deepEqual(state.termsDigest, sha256(market.termsText));
    checkInstruction(open, fundChallenge(program, signerRef(market.record), signerRef(maker), taker,
      { ...state, termsBytes: Buffer.from(market.termsText) }));
    assert.deepEqual(balances(open, market.record), [0n, rent + fee]);
    assert.deepEqual(balances(relayTx, market.record), [rent + fee, rent]);
    assert.ok(open.slot < acceptBy);
  }
  checkInstruction(accepted, acceptChallenge(program, paid.record, signerRef(taker), maker,
    { ...yes, termsBytes: Buffer.from(paid.termsText) }));
  checkInstruction(publication, publishReceiptInstruction(anchor, signerRef(paid.receipt), signerRef(maker), Buffer.from(receiptText)));
  checkInstruction(publication, admitConditionalReceipt(verifier, paid.evidence, paid.receipt));
  checkInstruction(relayTx, settleAndPay(program, paid.record, signerRef(relayer), paid.evidence));
  checkInstruction(relayTx, voidAndRefund(program, refund.record, maker));
  assert.notEqual(relayer, maker);
  assert.notEqual(relayer, taker);
  assert.equal(messageOf(relayTx).accountKeys[0], relayer);
  assert.equal(Number(messageOf(relayTx).header.numRequiredSignatures), 1);
  const [relayerBefore, relayerAfter] = balances(relayTx, relayer);
  const [makerBefore, makerAfter] = balances(relayTx, maker);
  assert.equal(relayerAfter - relayerBefore, fee - relayTx.meta.fee);
  assert.equal(makerAfter - makerBefore, fee);
  assert.equal(action.programAddress, verifier);
  assert.equal(gate.receiptProgram, anchor);
  assert.equal(gate.receipt, paid.receipt);
  assert.equal(gate.publisher, maker);
  assert.equal(gate.cutoff, cutoff);
  assert.equal(gate.status, 'delivered');
  assert.deepEqual(gate.receiptDigest, sha256(receiptText));
  assert.ok(verifyReceiptAnchor(receipt, anchor, maker, Buffer.from(receiptText)));
  assert.equal(gate.decisionSlot, publication.slot);
  assert.ok(paidOpen.slot <= accepted.slot && accepted.slot < acceptBy && accepted.slot <= publication.slot);
  assert.ok(publication.slot < cutoff && cutoff <= relayTx.slot && relayTx.slot < resolveBy);
  assert.equal(yes.status, 'yes');
  assert.equal(yes.winner, maker);
  assert.equal(yes.oracle, relayer);
  assert.equal(yes.oracleCredit, fee);
  assert.equal(yes.decisionSlot, relayTx.slot);
  assert.equal(voided.status, 'void');
  assert.equal(voided.oracleCredit, 0n);
  assert.equal(voided.decisionSlot, relayTx.slot);
  return { verified: true, cluster: 'devnet', program, paid: paid.record, refunded: refund.record,
    transaction: signatures.relay, relayerPaidLamports: fee.toString(), feeLamports: relayTx.meta.fee.toString(),
    refundedLamports: fee.toString(), rentRemainingPerAccount: rent.toString() };
}

async function run(rpc, program, verifier, anchor, payerFile, output) {
  const maker = await createKeyPairSignerFromBytes(Uint8Array.from(JSON.parse(readFileSync(payerFile, 'utf8'))));
  const [taker, relayer, ...signers] = await Promise.all(Array.from({ length: 8 }, () => generateKeyPairSigner()));
  const receiptText = JSON.stringify({ kind: 'foundra-aura/devnet-reserve-demo', version: 1, market: signers[0].address });
  const receiptBytes = Buffer.from(receiptText);
  const [now, marketRent, gateRent, receiptRent] = await Promise.all([
    rpc.getSlot({ commitment }).send(timeout()),
    ...[CHALLENGE_SIZE, CONDITIONAL_ACCOUNT_SIZE, RECEIPT_ACCOUNT_SIZE].map(size =>
      rpc.getMinimumBalanceForRentExemption(BigInt(size)).send(timeout())),
  ]);
  const acceptBy = now + 160n;
  const cutoff = now + 185n;
  const resolveBy = now + 520n;
  const [paidRecord, paidGate, paidReceipt, refundRecord, refundGate, absentReceipt] = signers;
  const terms = (record, evidence, receipt) => ({
    record: record.address, evidence: evidence.address, receipt: receipt.address,
    termsText: JSON.stringify({ rule: 'receipt-admission-by-cutoff', record: record.address,
      evidence: evidence.address, receipt: receipt.address, receiptDigest: sha256(receiptBytes).toString('hex'),
      cutoff: cutoff.toString(), relayReserveLamports: demoReserve.toString() }),
  });
  const paid = terms(paidRecord, paidGate, paidReceipt);
  const refund = terms(refundRecord, refundGate, absentReceipt);
  const report = { format: 'foundra-aura/devnet-reserve/v1', program, verifier, anchor,
    maker: maker.address, taker: taker.address, relayer: relayer.address, receiptText, paid, refund,
    acceptBy: acceptBy.toString(), cutoff: cutoff.toString(), resolveBy: resolveBy.toString(),
    reserve: demoReserve.toString(), rent: marketRent.toString(), signatures: {} };
  writeFileSync(output, JSON.stringify(report, null, 2) + '\n', { flag: 'wx' });

  async function send(stage, payer, ...instructions) {
    const { value: blockhash } = await rpc.getLatestBlockhash({ commitment }).send(timeout());
    const transaction = await pipe(createTransactionMessage({ version: 0 }),
      message => setTransactionMessageFeePayerSigner(payer, message),
      message => setTransactionMessageLifetimeUsingBlockhash(blockhash, message),
      message => appendTransactionMessageInstructions(instructions, message),
      signTransactionMessageWithSigners);
    const id = await rpc.sendTransaction(getBase64EncodedWireTransaction(transaction), {
      encoding: 'base64', preflightCommitment: commitment, skipPreflight: false,
    }).send(timeout());
    report.signatures[stage] = id;
    writeFileSync(output, JSON.stringify(report, null, 2) + '\n');
    console.log(stage + ' ' + id);
    await confirm(rpc, [id], commitment);
  }

  const create = (account, owner, size, rent) => getCreateAccountInstruction({
    payer: maker, newAccount: account, programAddress: owner, space: BigInt(size), lamports: rent,
  });
  const gateInstructions = (gate, receipt) => [
    create(gate, verifier, CONDITIONAL_ACCOUNT_SIZE, gateRent),
    initializeConditionalAction(verifier, gate, maker,
      { cutoff, receiptProgram: anchor, receipt: receipt.address, publisher: maker.address, receiptBytes },
      { expiry: resolveBy, cap: 1n, delegate: maker.address, actionBytes: Buffer.from('unused devnet demo backup') }),
  ];
  const offer = market => ({ makerChoice: OUTCOME.yes, acceptBy, cutoff, resolveBy, oracleFee: demoReserve,
    verifier, evidence: market.evidence, termsBytes: Buffer.from(market.termsText) });
  await send('setup', maker, ...gateInstructions(paidGate, paidReceipt), ...gateInstructions(refundGate, absentReceipt),
    getTransferSolInstruction({ source: maker, destination: relayer.address, amount: lamports(2_000_000n) }));
  await send('paidOpen', maker, create(paidRecord, program, CHALLENGE_SIZE, marketRent),
    fundChallenge(program, paidRecord, maker, taker.address, offer(paid)));
  await send('refundOpen', maker, create(refundRecord, program, CHALLENGE_SIZE, marketRent),
    fundChallenge(program, refundRecord, maker, taker.address, offer(refund)));
  await send('accepted', maker, acceptChallenge(program, paidRecord.address, taker, maker.address, offer(paid)));
  await send('publication', maker, create(paidReceipt, anchor, RECEIPT_ACCOUNT_SIZE, receiptRent),
    publishReceiptInstruction(anchor, paidReceipt, maker, receiptBytes),
    admitConditionalReceipt(verifier, paidGate.address, paidReceipt.address));

  console.log('Waiting until devnet slot ' + cutoff);
  const stopWaitingAt = Date.now() + 4 * 60_000;
  while (await rpc.getSlot({ commitment }).send(timeout()) < cutoff) {
    if (Date.now() >= stopWaitingAt) throw new Error('Devnet has not reached the cutoff. Use the saved report to check both offers.');
    await delay(2400);
  }
  await send('relay', relayer, settleAndPay(program, paidRecord.address, relayer, paidGate.address),
    voidAndRefund(program, refundRecord.address, maker.address));
  await confirm(rpc, Object.values(report.signatures), 'finalized');
  console.log(JSON.stringify(await verify(rpc, report), null, 2));
}

if (import.meta.main) {
  try {
    const [mode, ...args] = process.argv.slice(2);
    if (mode === 'verify' && args.length === 1) {
      const report = JSON.parse(readFileSync(args[0], 'utf8'));
      console.log(JSON.stringify(await verify(await connectDevnet(), report), null, 2));
    } else if (mode === 'run' && args.length === 5) {
      const [reserve, verifier, anchor, payer, output] = args;
      await run(await connectDevnet(), address(reserve), address(verifier), address(anchor), payer, output);
    } else {
      throw new Error('Use verify proof.json or run reserve-program verifier-program anchor-program devnet-payer.json proof.json.');
    }
  } catch (error) {
    console.error(error);
    process.exitCode = 1;
  }
}
