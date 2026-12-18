// Public synthetic keys and a local bank. Demonstrates the trust boundary between
// a contract-bound result and the verdict reviewers actually endorsed.
import assert from 'node:assert/strict';
import { createPrivateKey, createPublicKey, sign } from 'node:crypto';
import { readFileSync } from 'node:fs';
import { spawnSync } from 'node:child_process';
import * as sdk from '@solana/kit';
import { FailedTransactionMetadata, LiteSVM } from 'litesvm';
import {
  AURA_INDEPENDENT_MARKET_SIZE, challengeAuraProofMarket, decodeAuraIndependentMarket,
  finalizeAuraIndependentMarket, fundAuraIndependentMarket, prepareAuraIndependentMarket,
  releaseAuraIndependentMarket, reportAuraProofMarket, reviewAuraProofMarket,
} from '../../aura-independent-client.mjs';
import { observationSigningBytes, verifiedLeanInput, sha256 } from '../../pilot/aura-sports-receipt.mjs';

const bytes = value => Buffer.from(JSON.stringify(value));
const key = createPrivateKey({ format: 'der', type: 'pkcs8',
  key: Buffer.concat([Buffer.from('302e020100300506032b657004220420', 'hex'), Buffer.alloc(32, 97)]) });
const pub = Buffer.from(createPublicKey(key).export({ format: 'jwk' }).x, 'base64url');
const event = { sourceId: 'test-league', keyId: sha256(pub), eventId: 'game-7', edition: 'final',
  revision: 1, participants: ['A', 'B'] };
const terms = { ruleVersion: 'participant-wins-v1', ...event, selection: 'A', notBefore: 100, notAfter: 200 };
const contract = bytes({ schema: 'foundra-aura/sports-contract/v1', publicKey: pub.toString('base64'), terms });
const statement = (winner, changes = {}) => {
  const observation = { ...event, publishedAt: 150, status: 'final', winner, ...changes };
  const signature = sign(null, observationSigningBytes(observation), key).toString('base64');
  return bytes({ schema: 'foundra-aura/sports-receipt/v1', observation, signature });
};
const official = statement('A');
const alternate = statement('B');
const elf = readFileSync(new URL('../../build/aura-independent-market.so', import.meta.url));
assert.equal(sha256(elf), '1a90c756c404378d0b2904884770197e776a91b1c5b28aac5470f948863a2260');
const [programKey, yes, no, fee, ...jury] = await Promise.all(Array.from({length: 10}, (_, i) =>
  sdk.createKeyPairSignerFromPrivateKeyBytes(new Uint8Array(32).fill(i + 61))));
const publishers = jury.slice(0,3), reviewers = jury.slice(3), program = programKey.address;
const template = new LiteSVM();
const reserve = template.minimumBalanceForRentExemption(0n);
const deposit = template.minimumBalanceForRentExemption(BigInt(AURA_INDEPENDENT_MARKET_SIZE));
let market;
for (let i = 1; i < 256 && !market; i++) {
  try {
    market = await prepareAuraIndependentMarket({ program, yesWallet: yes.address, noWallet: no.address,
      yesStake: 120000n, noStake: 280000n, walletReserve: reserve, publishers: publishers.map(k=>k.address),
      reviewers: reviewers.map(k=>k.address), acceptBy: 5n, cutoff: 10n, reportBy: 20n, challengeBy: 30n,
      resolveBy: 40n, termsDocument: contract, nonce: new Uint8Array(32).fill(i) });
  } catch (e) { if (!e.message.includes('required PDA bump')) throw e; }
}
assert.ok(market);

const markets = [];
async function replay(choice) {
  const bank = new LiteSVM().withSigverify(true);
  bank.addProgram(program, elf);
  bank.warpToSlot(1n);
  for (const k of [yes,no,fee]) bank.airdrop(k.address, sdk.lamports(100000000n));
  const send = async (ix, signers = []) => {
    const tx = await sdk.pipe(sdk.createTransactionMessage({version:0}),
      m=>sdk.setTransactionMessageFeePayerSigner(fee,m),
      m=>bank.setTransactionMessageLifetimeUsingLatestBlockhash(m),
      m=>sdk.appendTransactionMessageInstruction(ix,m),
      m=>sdk.addSignersToTransactionMessage(signers,m), sdk.signTransactionMessageWithSigners);
    const out = bank.sendTransaction(tx);
    assert.ok(!(out instanceof FailedTransactionMetadata), out.toString());
    bank.expireBlockhash();
  };
  const read = () => decodeAuraIndependentMarket(program, market.market, bank.getAccount(market.market).data);
  await send(fundAuraIndependentMarket(market, deposit), [yes,no]);
  const commitment = (await read()).termsHash.toString('hex');
  assert.equal(commitment, sha256(contract));
  bank.warpToSlot(10n);
  for (const k of publishers.slice(0,2))
    await send(reportAuraProofMarket(market, k.address, 'yes', official), [k]);
  bank.warpToSlot(20n);
  await send(challengeAuraProofMarket(market, no.address, 'no', official), [no]);
  bank.warpToSlot(30n);
  for (const k of reviewers.slice(0,2))
    await send(reviewAuraProofMarket(market, k.address, choice, official), [k]);
  bank.warpToSlot(40n);
  markets.push(Array.from(bank.getAccount(market.market).data));
  await send(finalizeAuraIndependentMarket(market));
  const record = await read();
  assert.equal(record.reviews.length, 2);
  for (const r of record.reviews) assert.equal(r.evidenceHash.toString('hex'), sha256(official));
  const credits = [];
  for (const [side,k] of [['yes',yes],['no',no]]) {
    const before = bank.getBalance(k.address);
    await send(releaseAuraIndependentMarket(market, side));
    credits.push(Number(bank.getBalance(k.address)-before));
  }
  assert.equal(record.status,'paid-'+choice);
  assert.deepEqual(credits, choice === 'yes' ? [1050240,650240] : [650240,1050240]);
  return {commitment, decision:record.status, credits};
}
const aligned = await replay('yes');
const contrary = await replay('no');
assert.equal(aligned.commitment, contrary.commitment);
const verify = r => verifiedLeanInput(aligned.commitment, contract, r);
const tampered = JSON.parse(official);
tampered.observation.winner = 'B';
assert.throws(()=>verify(bytes(tampered)), /signature rejected/);
assert.throws(()=>verifiedLeanInput(aligned.commitment, bytes({}), official), /commitment mismatch/);
const cases = { winnerA:[official], winnerB:[alternate], identical:[official,official],
  missing:[], conflict:[official,alternate], reversed:[alternate,official],
  stale:[statement('A',{revision:0})], outOfWindow:[statement('A',{publishedAt:201})],
  unfinished:[statement('',{status:'inProgress'})], draw:[statement('',{status:'draw'})] };
const boundTerms = verifiedLeanInput(aligned.commitment, contract).terms;
const input = Object.values(cases).map(batch => ({
  terms: boundTerms, markets,
  observations: batch.map(r => {
    const digest = Buffer.from(sha256(r), 'hex');
    return { observation:verify(r).observation, digest:[0,8,16,24].map(i=>digest.readBigUInt64LE(i).toString()) };
  }),
}));
const cli = spawnSync('lean',['--run','proof/independent/RuleCLI.lean'],{
  input: JSON.stringify(input), encoding:'utf8', timeout:60000,
});
assert.equal(cli.status,0,cli.stderr+cli.stdout);
const results = JSON.parse(cli.stdout);
const tags = results.map(row=>row[0]);
const refund = [6,770240,930240];
for (const [index, [,checked]] of results.entries()) {
  const first = index === 0 || index === 2 ? [2,1050240,650240] : refund;
  assert.deepEqual(checked,[first,refund]);
}
assert.deepEqual(tags,[2,3,2,6,6,6,6,6,6,6]);
console.log(JSON.stringify({synthetic:true, selection:'A', signedWinner:'A', receipt:sha256(official),
  checkedOnOfficial: { yesVotes:results[0][1][0], noVotes:results[0][1][1], fields:['status','yesCredit','noCredit'] },
  creditOrder:['yes','no'], aligned, contrary, gate:Object.fromEntries(Object.keys(cases).map((k,i)=>
    [k,({2:'yes',3:'no',6:'refund'})[tags[i]]])), tamperedSignatureRejected:true, changedTermsRejected:true}));
