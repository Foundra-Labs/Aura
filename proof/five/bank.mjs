// Local, signed bank trials. External truth and hidden common ownership
// are labels for the experiments. Neither is available to the program.
import assert from 'node:assert/strict';
import { readFileSync } from 'node:fs';
import { enroll, observe, resign, testProof, wrappedCopy } from './receipts.mjs';
import * as sdk from '@solana/kit';
import { getCreateAccountInstruction, getTransferSolInstruction } from '@solana-program/system';
import { FailedTransactionMetadata, LiteSVM } from 'litesvm';
import {
  AURA_INDEPENDENT_MARKET_SIZE, challengeAuraProofMarket, finalizeAuraIndependentMarket,
  fundAuraIndependentMarket, prepareAuraIndependentMarket, releaseAuraIndependentMarket,
  reportAuraProofMarket, reviewAuraProofMarket,
} from '../../aura-independent-client.mjs';
import {
  programKey, program, earnedProgramKey, event, journal, observers, earned, boards, termsDocument,
  termsHash, encode, sha, addresses, seeded, yes, no, payer, sink, publishers, reviewers, sources,
} from './params.mjs';

const { WRITABLE, WRITABLE_SIGNER, READONLY, READONLY_SIGNER } = sdk.AccountRole;
const hex = bytes => sha(bytes).toString('hex');
const keys = signers => Buffer.concat(signers.map(encode));
const account = (key, role = READONLY) => ({ address: key.address, role });
const instruction = (accounts, ...chunks) => ({ programAddress: program, accounts, data: Buffer.concat(chunks) });
function words(...values) {
  const bytes = Buffer.alloc(8 * values.length);
  values.forEach((v, i) => bytes.writeBigUInt64LE(BigInt(v), i * 8));
  return bytes;
}
const rent = new LiteSVM();
const minimum = size => rent.minimumBalanceForRentExemption(BigInt(size));
const reserve = minimum(0), deposit = minimum(1184);
const yesStake = 120_000n, noStake = 280_000n, pot = yesStake + noStake;
const terms = {
  program, yesWallet: yes.address, noWallet: no.address, yesStake, noStake, walletReserve: reserve,
  publishers: addresses(publishers), reviewers: addresses(reviewers), termsDocument,
  acceptBy: 5n, cutoff: 10n, reportBy: 20n, challengeBy: 30n, resolveBy: 40n,
};
const { cutoff, resolveBy } = terms;
const earnedProgram = earnedProgramKey.address;
const earnedElf = readFileSync(new URL('../../build/aura-earned.so', import.meta.url));
assert.equal(hex(earnedElf), '018b1804966eb92354e6360310221933ebdeddae08c01b4d3fb63fc9b996a4d6');
const councilProgram = sdk.address('912xAxHVgYhV2ckgsdc5iv7UKW3UNAkvbrZyd5tdttqx');
const sysvar = { address: sdk.address('Sysvar1nstructions1111111111111111111111111') };
const [otherEvent, otherJournal, clone, wrongOwner, badSysvar, wrongSigner] =
  await Promise.all([82,83,84,85,86,87].map(seeded));
const rejected = {};
let maxPacketBytes = 0;

// The Council histories are synthetic inputs. Successful claims always
// use native instructions. Separate fault-injection tests below also
// simulate stale lock and decision markers only after the trial ends.
function boardSnapshot(g) {
  const board = Buffer.alloc(4448);
  words(1).copy(board);
  const masks = Array.from({length: 8}, () => [0n, 0n]);
  for (let seat = 0; seat < 32; seat++) {
    const circle = seat % 4;
    // Each of the three snapshots has a different pattern of mixed votes.
    const choice = ((seat >> (2 + g)) & 1);
    words(circle + 1, 0, choice + 1, 2 - choice).copy(board, 352 + 128 * seat + 16);
    masks[circle][choice] |= 1n << BigInt(seat);
    masks[circle + 4][1 - choice] |= 1n << BigInt(seat);
  }
  const proposal = sha(Buffer.concat([Buffer.from('aura-audit-pilot'), encode(boards[g])]));
  return { board, masks, proposal };
}
const snapshots = boards.map((_, g) => boardSnapshot(g));

function bankTrial(elf) {
  const bank = new LiteSVM().withSigverify(true);
  bank.addProgram(earnedProgram, earnedElf);
  if (elf) bank.addProgram(program, elf);
  bank.warpToSlot(1n);
  for (const key of [yes, no, payer, sink]) bank.airdrop(key.address, sdk.lamports(1_000_000_000n));
  const balance = address => bank.getBalance(address) ?? 0n;
  const data = key => {
    const acc = bank.getAccount(key.address);
    return acc.exists ? Buffer.from(acc.data) : null;
  };
  // Exclude only transaction fees. A failed instruction must not change
  // the evidence, claim record, market, either wallet or any other input.
  const before = ixs => [...new Set([event.address, journal.address, yes.address, no.address,
    ...ixs.flatMap(ix => ix.accounts.map(a => a.address))])].filter(a => a !== payer.address)
    .map(a => [a, balance(a), data({address:a})]);
  async function send(input, signers = [], failure, at) {
    const list = Array.isArray(input) ? input : [input];
    const snapshot = failure && before(list);
    const tx = await sdk.pipe(sdk.createTransactionMessage({version: 0}),
      m => sdk.setTransactionMessageFeePayerSigner(payer, m),
      m => bank.setTransactionMessageLifetimeUsingLatestBlockhash(m),
      m => sdk.appendTransactionMessageInstructions(list, m),
      m => sdk.addSignersToTransactionMessage(signers, m), sdk.signTransactionMessageWithSigners);
    const length = sdk.getTransactionEncoder().encode(tx).length;
    assert.ok(length <= 1232, 'Transaction exceeds the Solana packet limit');
    maxPacketBytes = Math.max(maxPacketBytes, length);
    const result = bank.sendTransaction(tx);
    bank.expireBlockhash();
    assert.equal(result instanceof FailedTransactionMetadata, !!failure, (failure ?? 'accept') + ' ' + result);
    if (failure) {
      const which = at ?? list.length - 1;
      assert.equal(result.err().index, which, failure + ' ' + result);
      assert.deepEqual(before(list), snapshot, failure);
      rejected[failure] = (rejected[failure] ?? 0) + 1;
    }
  }
  async function create(key, size, owner = program) {
    await send(getCreateAccountInstruction({ payer, newAccount: key, programAddress: owner,
      lamports: sdk.lamports(minimum(size)), space: BigInt(size) }), [key]);
    assert.equal(bank.getAccount(key.address).programAddress, owner);
    assert.deepEqual(data(key), Buffer.alloc(size));
  }
  function inject(key, owner, bytes) {
    bank.setAccount({address:key.address, executable:false, data:bytes, programAddress:owner,
      space:BigInt(bytes.length), lamports:sdk.lamports(minimum(bytes.length))});
  }
  async function start(g, record = earned[g]) {
    const {board, proposal} = snapshots[g];
    await create(record, 5000, earnedProgram);
    await send({programAddress: earnedProgram, accounts:[account(record,WRITABLE_SIGNER), account(boards[g])],
      data:Buffer.concat([words(0,0,0,0),proposal])}, [record]);
    const image = data(record);
    assert.deepEqual(image.subarray(40,104), Buffer.concat([encode(boards[g]),proposal]));
    assert.deepEqual(image.subarray(552), board);
  }
  async function claim(g, job, actor, {record = earned[g], error, inaccurate = false} = {}) {
    const [x,y] = snapshots[g].masks[job];
    const ix = {programAddress:earnedProgram, accounts:[account(record,WRITABLE),account(actor,READONLY_SIGNER)],
      data:Buffer.concat([words(1,job,inaccurate ? x ^ 1n : x,y),snapshots[g].proposal])};
    await send(ix, [actor], error);
    if (!error) {
      const offset = 104 + 56 * job;
      assert.deepEqual(data(record).subarray(offset, offset + 56), Buffer.concat([words(1),encode(actor),words(x,y)]));
    }
  }
  async function earn() {
    for (const [g, key] of boards.entries()) {
      inject(key,councilProgram,snapshots[g].board);
      await start(g);
      for (let i = 0; i < 3; i++) {
        const actor = observers[3*g+i];
        await claim(g,i,actor,{error:'false-recount',inaccurate:true});
        await claim(g,i,actor);
        await claim(g,i,wrongSigner,{error:'reused-job'});
        await claim(g,i+4,actor);
      }
      assert.equal(data(earned[g]).readBigUInt64LE(8), 6n * 2n**55n);
    }
    inject(wrongOwner, councilProgram, data(earned[0]));
  }
  return {bank, balance, data, send, create, claim, start, earn};
}

const admissions = enroll({program,event,observers,earned,boards});
const normal = observe(termsHash), shared = observe(termsHash,'shared');
const emptyJournal = Buffer.concat([words(9),encode(event),words(0),Buffer.alloc(9 * 240)]);
const rowOffset = i => 48 + 240 * i;
function registration(i) {
  const {credential, sensor, enrolledHead} = admissions[i];
  const g = Math.floor(i/3);
  return Buffer.concat([credential, sensor, enrolledHead, encode(earned[g]), encode(boards[g]), Buffer.alloc(64)]);
}
const admittedJournal = Buffer.concat([words(9),encode(event),words(9),...admissions.map((_, i) => registration(i))]);
const ordered = keys(observers);
const rosterHash = sha(Buffer.concat([ordered,admittedJournal]));
const initialEvent = Buffer.concat([words(8,0),termsHash,sha(ordered),words(cutoff,resolveBy),ordered,Buffer.alloc(288)]);
const init = (e,j,wallets=observers) => instruction([account(e,WRITABLE_SIGNER),account(j,WRITABLE_SIGNER)],
  words(8),termsHash,words(cutoff,resolveBy),keys(wallets));
function admit(i, {actor=observers[i], record=earned[Math.floor(i/3)], evidence=admissions[i], ledger=journal}={}) {
  return instruction([account(event,WRITABLE),account(ledger,WRITABLE),account(actor,READONLY_SIGNER),account(record)],
    words(11,i), evidence.credential, evidence.sensor, evidence.enrolledHead);
}
const withEvent = (ix, e = event) => ({...ix,accounts:[...ix.accounts,account(e)]});
const post = (i, data, {actor=observers[i], ledger=journal, directory=sysvar}={}) =>
  instruction([account(event,WRITABLE),account(ledger,WRITABLE),account(actor,READONLY_SIGNER),account(directory)],data);
const seal = instruction([account(event,WRITABLE)],words(10),termsHash);
function swap(data, off, replacement) {
  const result = Buffer.from(data);
  replacement.copy(result, off);
  return result;
}

async function prepare(hash) {
  for (let i=1; i<=255; i++) {
    let base;
    try {
      base = await prepareAuraIndependentMarket({...terms,nonce:new Uint8Array(32).fill(i)});
    } catch (e) {
      if (e.message.includes('required PDA bump')) continue;
      throw e;
    }
    assert.deepEqual(base.termsHash,termsHash);
    const opening = Buffer.concat([base.opening,keys(sources),encode(event),hash]);
    assert.equal(opening.length,488);
    const seed = sha(Buffer.concat([opening,encode(yes),encode(no)]));
    const [address,bump] = await sdk.getProgramDerivedAddress({programAddress:program,seeds:['AUR8',seed]});
    if (bump !== 255) continue;
    const fund = withEvent(fundAuraIndependentMarket(base,minimum(AURA_INDEPENDENT_MARKET_SIZE)));
    fund.accounts[0].address = address;
    fund.accounts.push(account(journal));
    fund.data = Buffer.concat([opening,words(deposit)]);
    return {...base,opening,market:address,fund,address};
  }
  assert.fail('Failed to find PDA nonce');
}
const market = await prepare(rosterHash), legacy = await prepare(sha(ordered));
const finalize = finalizeAuraIndependentMarket(market);
const release = ['yes','no'].map(side=>releaseAuraIndependentMarket(market,side));
const funded = deposit + pot + 2n * reserve;

async function initialize(env) {
  const {send,create,data,earn,claim,start,balance} = env;
  await earn();
  await create(event,672);
  await create(journal,2208);
  await create(otherEvent,672);
  await create(otherJournal,2208);
  await send(init(otherEvent,otherJournal),[otherEvent,otherJournal]);
  const registrationIx = init(event,journal);
  await send({...registrationIx,accounts:[account(event,WRITABLE_SIGNER)]},[event],'v8-init');
  await send(init(event,journal,observers.with(8,observers[0])),[event,journal],'duplicate-wallet');
  await send(registrationIx,[event,journal]);
  assert.deepEqual(data(event),initialEvent);
  assert.deepEqual(data(journal),emptyJournal);
  await send(registrationIx,[event,journal],'repeat-init');
  await send(legacy.fund,[yes,no],'incomplete-funding');
  await send(market.fund,[yes,no],'early-roster');
  await send(admit(1),[observers[1]],'out-of-order');
  await send(admit(0,{record:wrongOwner}),[observers[0]],'wrong-earned-program');
  await send(admit(0,{record:earned[1]}),[observers[0]],'other-job-owner');
  await send(admit(0,{ledger:otherJournal}),[observers[0]],'other-admission-journal');
  await send(admit(0,{actor:wrongSigner}),[wrongSigner],'not-rostered');
  const unsigned = admit(0);
  unsigned.accounts[2].role = READONLY;
  await send(unsigned,[],'unsigned-enrollment');
  // A second genuine Earned record from the same board cannot count as
  // a second board. It also cannot substitute for a group's first record.
  await start(0,clone);
  await claim(0,1,observers[1],{record:clone});
  await claim(0,0,observers[3],{record:clone});
  await claim(0,4,observers[3],{record:clone});
  const expected = Buffer.from(emptyJournal);
  for (const [i,key] of observers.entries()) {
    if (i===1) {
      await send(admit(i,{record:clone}),[key],'only-one-earned-job');
      await claim(0,5,key,{record:clone});
      await send(admit(i,{record:clone}),[key],'substituted-group-record');
    }
    if (i===3) await send(admit(i,{record:clone}),[key],'repeated-council-board');
    const fresh = admissions[i], first = admissions[0];
    const reject = async (fields, label) => send(admit(i,{evidence:{...fresh,...fields}}),[key],label);
    await reject({sensor:fresh.credential},'self-sensor');
    await reject({credential:Buffer.alloc(40)},'empty-credential');
    await reject({sensor:swap(fresh.sensor,32,words(4))},'bad-sensor-prefix');
    await reject({enrolledHead:Buffer.alloc(32)},'empty-enrollment');
    if (i>0) {
      await reject({credential:first.credential},'reused-credential');
      await reject({sensor:first.sensor},'reused-sensor');
      await reject({sensor:first.credential},'cross-role-credential');
      await reject({credential:first.sensor},'cross-role-sensor');
      const opposite = Buffer.from(first.credential);
      opposite[32] ^= 1;
      await reject({credential:opposite},'negated-credential');
      await reject({enrolledHead:first.enrolledHead},'reused-enrollment');
    }
    await send(admit(i),[key]);
    registration(i).copy(expected,rowOffset(i));
    words(i+1).copy(expected,40);
    assert.deepEqual(data(journal),expected);
    await send(admit(i),[key],'repeat-registration');
  }
  assert.deepEqual(data(journal),admittedJournal);
  assert.deepEqual(data(event),swap(initialEvent,48,rosterHash));
  await send({...market.fund,accounts:market.fund.accounts.slice(0,5)},[yes,no],'v8-funding');
  await send({...market.fund,accounts:market.fund.accounts.with(5,account(otherJournal))},[yes,no],'other-funding-journal');
  await send(legacy.fund,[yes,no],'unbound-roster');
  await send(market.fund,[yes,no]);
  assert.equal(balance(market.address),funded);
  assert.equal(data(market).length,1184);
  assert.equal(data(market).readBigUInt64LE(280),8n);
  assert.deepEqual(data(market).subarray(120,152),termsHash);
  assert.deepEqual(data(market).subarray(1120),Buffer.concat([encode(event),rosterHash]));
}

async function invalidPosts(env, rows) {
  const {send} = env, {data,proof} = rows[0], actor = observers[0];
  const submit = post(0,data);
  await send(instruction([account(event,WRITABLE),account(actor,READONLY_SIGNER)],data.subarray(0,64)),
    [actor],'v8-unaudited-post');
  await send(submit,[actor],'no-precompile');
  await send([proof,post(0,data,{ledger:otherJournal})],[actor],'other-post-journal');
  await send([proof,post(0,data,{actor:wrongSigner})],[wrongSigner],'other-observer');
  await send([proof,post(0,data,{directory:badSysvar})],[actor],'wrong-instructions-sysvar');
  const unsigned = post(0,data);
  unsigned.accounts[2].role=READONLY;
  await send([proof,unsigned],[],'unsigned-post');
  for (const [offset,label] of [[63,'invalid-credential-signature'],[160,'invalid-sensor-signature']]) {
    const corrupted = Buffer.from(proof.data);
    corrupted[offset] ^= 1;
    await send([{...proof,data:corrupted},submit],[actor],label,0);
  }
  // The signatures remain valid after swapping the two complete entries.
  // The program must enforce their order against the registered roles.
  const swapped = Buffer.concat([proof.data.subarray(0,30),proof.data.subarray(127,224),
    proof.data.subarray(30,127),proof.data.subarray(224)]);
  await send([{...proof,data:swapped},submit],[actor],'swapped-key-roles');
  const duplicate = swap(proof.data,127,proof.data.subarray(30,127));
  await send([{...proof,data:duplicate},submit],[actor],'one-key-both-roles');
  await send([testProof(1,proof.data.subarray(224)),submit],[actor],'unregistered-pair');
  const transplant = testProof(0,sha(Buffer.concat([encode(programKey),encode(otherEvent),encode(actor),data])));
  await send([transplant,submit],[actor],'wrong-event-digest');
  const otherProgram = testProof(0,sha(Buffer.concat([encode(earnedProgramKey),encode(event),encode(actor),data])));
  await send([otherProgram,submit],[actor],'wrong-program-digest');
  const otherActor = testProof(0,sha(Buffer.concat([encode(programKey),encode(event),encode(wrongSigner),data])));
  await send([otherActor,submit],[actor],'wrong-observer-digest');
  for (const [offset,label] of [[48,'score'],[64,'sample'],[96,'enrollment'],[128,'receipt']]) {
    const changed = Buffer.from(data);
    changed[offset] ^= 1;
    await send([proof,post(0,changed)],[actor],'altered-'+label);
  }
  for (const [offset,value,label] of [[16,sha('alternate terms'),'terms'],[64,Buffer.alloc(32),'empty-sample'],
    [96,rows[1].enrolledHead,'wrong-parent'],[128,Buffer.alloc(32),'empty-head'],[8,words(9),'bad-seat']]) {
    const changed = swap(data,offset,value);
    await send([resign(0,changed),post(0,changed)],[actor],'signed-'+label);
  }
}

async function advise(env) {
  const {send,bank,balance,data} = env;
  const allegation = Buffer.concat([termsHash,words(0,9)]);
  for (const [i,key] of sources.entries()) {
    await send(instruction([account(market,WRITABLE),account(key,READONLY_SIGNER)],words(7,i),allegation),[key]);
  }
  for (const key of publishers) await send(reportAuraProofMarket(market,key.address,'no',allegation),[key]);
  bank.warpToSlot(terms.reportBy);
  await send(challengeAuraProofMarket(market,yes.address,'yes',Buffer.concat([termsHash,words(8,2)])),[yes]);
  bank.warpToSlot(terms.challengeBy);
  for (const key of reviewers) await send(reviewAuraProofMarket(market,key.address,'no',allegation),[key]);
  for (let i=0;i<3;i++) {
    assert.deepEqual(data(market).subarray(1048+i*24,1072+i*24), words(1,0,9));
    for (const p of [288,784]) assert.equal(data(market).readBigUInt64LE(p+i*48),3n);
  }
  assert.equal(data(market).readBigUInt64LE(544),2n);
  for (const key of [yes,no]) await send(getTransferSolInstruction({
    source:key,destination:sink.address,amount:sdk.lamports(balance(key.address)),
  }),[key]);
}

const elf = readFileSync(new URL('../../build/aura-five.so', import.meta.url));
assert.equal(hex(elf), '3da7d517dcdc322da1b84c661df58311bad3c5b556e02ca0f5fdd9a0a9c05a33');
const v10Elf = readFileSync(new URL('../../build/aura-enforce.so', import.meta.url));
assert.equal(hex(v10Elf), '84c6c15e1a99e88052469beb51e0a614256eda7445d597cd85466bd0013e3877');
const labels = {1:'pending', 2:'yes', 3:'no', 6:'tie'};
const classify = ([a,b]) => a>b ? 2 : a<b ? 3 : 6;
const variant = vector => observe(termsHash,vector);
// Each row is fully signed and checked against the disclosed receipt.
// The separate histories use identical enrollment and market terms.
const cases = [
  {name:'late', rows:normal, before:8, late:1, status:2},
  {name:'all', rows:normal, before:9, status:2},
  {name:'no-quorum', rows:normal, before:5, status:1},
  {name:'v9-late', rows:variant('333222222'), before:7, status:1},
  {name:'v10-late', rows:variant('332322222'), before:8, status:1},
  // Seats 0,1,4,5,6 show the V10 failure with five rescaled images
  // of the same false scoreboard. Publishing the ninth cannot fix it.
  {name:'shared-source', rows:shared, before:8, status:1},
  {name:'five-four', rows:shared, before:9, status:1},
  {name:'five-four-reversed', rows:shared, before:9, status:1, world:[1,3]},
  {name:'two-groups', rows:variant('333333222'), before:9, status:1},
  {name:'third-unrepresented', rows:variant('222222333'), before:6, status:1},
  {name:'no', rows:variant('233233233'), before:9, status:3, world:[1,3]},
  {name:'tie', rows:variant('366366366'), before:9, status:6, world:[2,2]},
  {name:'false-tie', rows:variant('662266622'), before:8, status:1},
  // Five wrong reports split between No and tie. Six reports contradict
  // each rival outcome. All groups contain a correct report.
  {name:'mixed', rows:variant('236236223'), before:9, status:2},
  // Five false Yes reports compared against a real No outcome.
  {name:'false-yes', rows:variant('223322233'), before:8, status:1, world:[1,3]},
  // Deliberately violates both alternatives. Six false observations
  // span all three groups. The public transcript admits the wrong result.
  {name:'outside-model', rows:variant('332332332'), before:9, status:3},
];
function independent(votes,budget) {
  const values = [2,3,6];
  const qualifying = values.filter(v => votes.filter(x => v===x).length >= 4);
  const candidates = values.filter(v => {
    const disagrees = x => x !== 0 && x !== v;
    return votes.filter(disagrees).length <= budget ||
      [0,3,6].some(i => !votes.slice(i,i+3).some(disagrees));
  });
  const legacy = qualifying.length===1 ? qualifying[0] : 1;
  const allowed = candidates.length===1 && legacy===candidates[0] ? legacy : 1;
  return {legacy,candidates,allowed};
}
let witness;
async function run({name,rows,before,late=0,status,world=[3,1]},first,control=false) {
  const env = bankTrial(control ? v10Elf : elf);
  const {send,bank,balance,data} = env;
  const balances = () => [yes.address,no.address,market.address].map(balance);
  await initialize(env);
  const expectedEvent = swap(initialEvent,48,rosterHash);
  const expectedJournal = Buffer.from(admittedJournal);
  const submit = (i,error) => send([rows[i].proof,post(i,rows[i].data)],[observers[i]],error);
  bank.warpToSlot(cutoff-1n);
  await submit(0,'premature-post');
  bank.warpToSlot(cutoff);
  await send(admit(0,{ledger:otherJournal}),[observers[0]],'mismatched-journal-after-cutoff');
  const expired = admit(0);
  expired.accounts[0] = account(otherEvent,WRITABLE);
  expired.accounts[1] = account(otherJournal,WRITABLE);
  await send(expired,[observers[0]],'expired-registration');
  await invalidPosts(env,rows);
  await advise(env);
  const start = balances();
  assert.deepEqual(start,[0n,0n,funded]);
  async function publish(i) {
    const {score:[a,b],sample,receiptHead} = rows[i];
    const now = bank.getClock().slot;
    await submit(i);
    words(a>b ? 2 : a<b ? 3 : 6,a,b,now).copy(expectedEvent,384+i*32);
    Buffer.concat([sample,receiptHead]).copy(expectedJournal,rowOffset(i)+176);
    assert.deepEqual(data(event),expectedEvent);
    assert.deepEqual(data(journal),expectedJournal);
    await submit(i,'duplicate-report');
    if (i===0) {
      if (rows === normal) {
        // Fresh, individually valid signatures on a second receipt and both
        // native endorsements. Changing the transport wrapper preserves
        // the canonical sample digest already recorded by the first seat.
        const copy = wrappedCopy(1,0);
        assert.deepEqual(copy.sample,sample);
        assert.notDeepEqual(copy.receiptHead,receiptHead);
        assert.notDeepEqual(copy.receiptHead,rows[1].receiptHead);
        assert.deepEqual(copy.data.subarray(64,96),sample);
        assert.deepEqual(copy.data.subarray(96,128),rows[1].enrolledHead);
        assert.deepEqual(copy.data.subarray(128),copy.receiptHead);
        await send([copy.proof,post(1,copy.data)],[observers[1]],'copied-wrapper');
      }
      // These further checks use only compact endorsements. The program
      // detects repeated sample or observation identifiers independently.
      for (const [offset,replacement,label] of [[64,sample,'sample'],[128,receiptHead,'receipt']]) {
        const repeated = swap(rows[1].data,offset,replacement);
        await send([resign(1,repeated),post(1,repeated)],[observers[1]],'reused-'+label);
      }
      const update = swap(rows[0].data,48,Buffer.concat([words(b,a),sha('new sample'),rows[0].enrolledHead,sha('new receipt')]));
      await send([resign(0,update),post(0,update)],[observers[0]],'overwrite-with-new-head');
    }
  }
  bank.warpToSlot(resolveBy-1n);
  for (let i=0;i<before;i++) await publish(i);
  await send(seal,[],'early-seal');
  await send(withEvent(finalize),[],'early-finalize');
  bank.warpToSlot(resolveBy);
  const baseline = data(market);
  const reviewEventSha256 = hex(data(event));
  await send(withEvent(finalize),[],'no-lock');
  await send(withEvent(release[first]),[],'unfinalized-release');
  if (late || status===1) {
    await send(seal,[],'blocked-at-review');
    bank.warpToSlot(resolveBy+1000n);
    await send(seal,[],'still-blocked-after-review');
    await send(withEvent(finalize),[],'no-timeout-refund');
    await send(withEvent(release[first]),[],'no-timeout-release');
    assert.deepEqual(balances(),start);
    assert.deepEqual(data(market),baseline);
    assert.equal(baseline.readBigUInt64LE(0),1n);
    for (let i=before;i<before+late;i++) await publish(i);
  }
  const scores = rows.map((r,i) => i<before+late ? r.score : null);
  const votes = scores.map(score => score ? classify(score) : 0);
  const v10 = independent(votes,4);
  const v11 = independent(votes,5);
  const {legacy:prior,candidates,allowed} = control ? v10 : v11;
  assert.ok(v10.candidates.every(x => v11.candidates.includes(x)));
  if (v10.allowed!==1 && v11.allowed!==1) assert.equal(v10.allowed,v11.allowed);
  assert.equal(status,allowed,name);
  const actual = classify(world);
  const falseRows = votes.filter(v => v && v !== actual).length;
  const covered = candidates.includes(actual);
  if (control) {
    assert.ok(!covered || status===1 || status===actual);
  } else if (name === 'outside-model') {
    assert.equal(covered,false);
    assert.notEqual(actual,status);
  } else {
    assert.equal(covered,true,name);
    assert.ok(status===1 || status===actual,name);
  }
  const meta = () => ({
    world, scores, votes, missing:9-before-late, late, sharedUpstream:rows===shared, slot:Number(bank.getClock().slot),
    falseRows, covered, legacy:labels[prior], v10:labels[v10.allowed],
    v10Candidates:v10.candidates.map(c=>labels[c]), candidates:candidates.map(c=>labels[c]), status,
    decision:labels[status], agreesWithWorld:status===1 ? null : status===actual,
    reviewEventSha256, journalSha256:hex(data(journal)), eventSha256:hex(data(event)), marketSha256:hex(baseline),
    start:start.map(Number), end:balances().map(Number),
  });
  if (status===1) {
    assert.deepEqual(data(event),expectedEvent);
    assert.deepEqual(data(journal),expectedJournal);
    // Simulate stale states from an older decision rule. The veto on
    // freeze is insufficient if finalize or release trusts a marker.
    // Both negative controls preserve real account data and lamports
    // except for explicitly injected lock, status and final slot fields.
    const forced = name.startsWith('five-four') ? 3 : prior;
    if (forced !== 1) {
      const liveEvent = bank.getAccount(event.address);
      const liveMarket = bank.getAccount(market.address);
      const locked = swap(expectedEvent,8,words(1));
      bank.setAccount({...liveEvent,data:locked});
      await send(withEvent(finalize),[],'audit-blocks-forced-lock');
      const stale = swap(swap(baseline,0,words(forced)),48,words(resolveBy));
      bank.setAccount({...liveMarket,data:stale});
      for (const i of [first,1-first])
        await send(withEvent(release[i]),[],i===0 ? 'audit-blocks-stale-yes' : 'audit-blocks-stale-no');
      assert.deepEqual(balances(),start);
      assert.deepEqual(data(event),locked);
      assert.deepEqual(data(market),stale);
      bank.setAccount(liveEvent);
      bank.setAccount(liveMarket);
    }
    assert.deepEqual(data(event),expectedEvent);
    assert.deepEqual(data(market),baseline);
    return {...meta(),partial:null};
  }

  await send(seal);
  words(1).copy(expectedEvent,8);
  assert.deepEqual(data(event),expectedEvent);
  assert.deepEqual(data(journal),expectedJournal);
  await send(seal,[],'repeat-seal');
  if (before+late<9) await submit(before+late,'post-locked');
  assert.deepEqual(data(market),baseline);
  if (name==='late' && first===0) {
    witness = {slot:Number(bank.getClock().slot),program:encode(programKey).toString('hex'),termsDocument};
    for (const [label,key] of Object.entries({market,event,journal})) {
      witness[label] = encode(key).toString('hex');
      witness[label+'Lamports'] = Number(balance(key.address));
      witness[label+'Data'] = data(key).toString('hex');
    }
  }
  await send(finalize,[],'finalize-no-event');
  await send(withEvent(finalize,otherEvent),[],'finalize-other-event');
  await send(withEvent(finalize));
  const expectedMarket = Buffer.from(baseline);
  words(status).copy(expectedMarket,0);
  words(bank.getClock().slot).copy(expectedMarket,48);
  assert.deepEqual(data(market),expectedMarket);
  assert.deepEqual(balances(),start);
  await send(withEvent(finalize),[],'repeat-finalize');
  const ledger = [...start];
  let partial;
  for (const i of [first,1-first]) {
    await send(release[i],[],'release-no-event');
    await send(withEvent(release[i],otherEvent),[],'release-other-event');
    await send(withEvent(release[i]));
    const amount = reserve + (status===6 ? [yesStake,noStake][i] : status===i+2 ? pot : 0n);
    ledger[i] += amount;
    ledger[2] -= amount;
    assert.deepEqual(balances(),ledger);
    words(1).copy(expectedMarket,936+i*8);
    assert.deepEqual(data(market),expectedMarket);
    assert.deepEqual(data(event),expectedEvent);
    assert.deepEqual(data(journal),expectedJournal);
    await send(withEvent(release[i]),[],'repeat-release');
    if (i===first) partial = balances().map(Number);
  }
  assert.equal(balance(market.address),deposit);
  return {...meta(),partial};
}

if (process.argv.includes('--witness')) {
  await run(cases[0],0);
  console.log(JSON.stringify(witness));
} else {
  const results = {};
  for (const test of cases) {
    const {partial:yesFirst,...a} = await run(test,0);
    const {partial:noFirst,...b} = await run(test,1);
    assert.deepEqual(a,b);
    results[test.name] = {...a,yesFirst,noFirst};
  }
  assert.ok(results.late.agreesWithWorld && results.all.agreesWithWorld);
  assert.deepEqual(results['shared-source'].votes,[3,3,2,2,3,3,3,2,0]);
  assert.equal(results['shared-source'].v10,'no');
  assert.equal(results['shared-source'].falseRows,5);
  assert.deepEqual(results['shared-source'].candidates,['yes','no']);
  assert.equal(results['shared-source'].decision,'pending');
  assert.deepEqual(results['five-four'].votes,[3,3,2,2,3,3,3,2,2]);
  assert.equal(results['five-four'].eventSha256,results['five-four-reversed'].eventSha256);
  assert.equal(results['five-four'].journalSha256,results['five-four-reversed'].journalSha256);
  assert.deepEqual(results['five-four'].end,results['five-four'].start);
  assert.equal(results['two-groups'].legacy,'no');
  assert.deepEqual(results['two-groups'].candidates,['yes','no']);
  assert.equal(results['false-tie'].v10,'tie');
  assert.equal(results['false-yes'].v10,'yes');
  assert.equal(results.mixed.falseRows,5);
  assert.equal(results.mixed.agreesWithWorld,true);
  assert.equal(results['outside-model'].falseRows,6);
  assert.equal(results['outside-model'].agreesWithWorld,false);
  assert.equal(new Set(Object.values(results).map(r => r.marketSha256)).size,1);
  // Run the archived V10 code in independent local banks at the same
  // synthetic program address, with byte-identical V11 signed terms
  // and disclosures. These are counterfactual local histories only.
  const v11Rejected = {...rejected};
  const controls = {};
  const expected = {'shared-source':3,'false-yes':2,'false-tie':6,'v10-late':2,'mixed':1};
  for (const [name,status] of Object.entries(expected)) {
    const test = {...cases.find(t=>t.name===name),status};
    const {partial:yesFirst,...a} = await run(test,0,true);
    const {partial:noFirst,...b} = await run(test,1,true);
    assert.deepEqual(a,b);
    const v11 = results[name];
    for (const field of ['world','votes','scores','start','marketSha256','journalSha256','reviewEventSha256'])
      assert.deepEqual(a[field],v11[field],name+' '+field);
    assert.equal(a.decision,v11.v10);
    assert.notEqual(a.decision,v11.decision);
    if (name === 'mixed') {
      assert.deepEqual(a.candidates,[]);
      assert.deepEqual(a.end,a.start);
      assert.equal(v11.agreesWithWorld,true);
    } else {
      assert.equal(a.agreesWithWorld,name==='v10-late');
      assert.deepEqual(v11.end,v11.start);
    }
    controls[name] = {...a,yesFirst,noFirst};
  }
  const v11Banks = 2*cases.length, v10Banks = 2*Object.keys(controls).length;
  console.log(JSON.stringify({
    v10ElfSha256:hex(v10Elf), elfSha256:hex(elf), earnedElfSha256:hex(earnedElf), termsSha256:termsHash.toString('hex'),
    rosterSha256:rosterHash.toString('hex'), boardSha256:snapshots.map(s=>hex(s.board)),
    termsDocument, scenarios:cases.length, v11Banks, v10Banks, banks:v11Banks+v10Banks, maxPacketBytes, earnedJobsPerRoster:18,
    balanceOrder:['yes','no','market'],unit:'lamports',rejected,v11Rejected,results,controls,
  }));
}
