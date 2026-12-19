// Local V11 only. The frozen file contains public synthetic material. The keys
// used by the fixture builder and the negative controls are deliberately
// reproducible from public labels and must never be used for a real market.
import assert from 'node:assert/strict';
import {
  createECDH, createHash, createPrivateKey, createPublicKey, ECDH, sign, verify,
} from 'node:crypto';
import { readFileSync, writeFileSync } from 'node:fs';
import { pathToFileURL } from 'node:url';
import { seal, recheck } from '../../aura-id/receipts.mjs';
import { canonical } from '../../aura-id/touch.mjs';

const file = new URL('./receipts.json', import.meta.url);
const verifier = 'Secp256r1SigVerify1111111111111111111111111';
const curve = 'prime256v1';
const order = 0xffffffff00000000ffffffffffffffffbce6faada7179e84f3b9cac2fc632551n;
const hex = buf => buf.toString('hex');
const sha = b => createHash('sha256').update(b).digest();
const leaf = v => hex(sha(canonical(v)));
const cat = (...parts) => Buffer.concat(parts);
const zero = '00'.repeat(32);
const profile = 'aura/v11/local-synthetic';
const addr = k => typeof k === 'string' ? k : k.address;
function parse(s, n) {
  assert.equal(typeof s, 'string');
  const b = Buffer.from(s, 'hex');
  assert.ok(b.length === n && hex(b) === s, 'Malformed byte vector');
  return b;
}
function addressBytes(s) {
  const abc = '123456789ABCDEFGHJKLMNPQRSTUVWXYZabcdefghijkmnopqrstuvwxyz';
  assert.ok(typeof s === 'string' && s.length <= 44);
  let n = 0n;
  for (const c of s) {
    const digit = abc.indexOf(c);
    assert.ok(digit >= 0);
    n = n * 58n + BigInt(digit);
  }
  const bytes = n ? Buffer.from(n.toString(16).padStart(Math.ceil(n.toString(16).length/2)*2,'0'), 'hex') : Buffer.alloc(0);
  const key = cat(Buffer.alloc(s.match(/^1*/)[0].length), bytes);
  assert.ok(key.length === 32 && hex(key) !== zero);
  return key;
}
function word(v) {
  const b = Buffer.alloc(8);
  b.writeBigUInt64LE(BigInt(v));
  return b;
}
function pointJwk(raw) {
  return { kty: 'EC', crv: 'P-256', x: raw.subarray(1,33).toString('base64url'),
    y: raw.subarray(33).toString('base64url') };
}
function publicKey(compressed) {
  assert.ok(compressed[0] === 2 || compressed[0] === 3);
  const raw = ECDH.convertKey(compressed, curve, undefined, undefined, 'uncompressed');
  return createPublicKey({ format: 'jwk', key: pointJwk(raw) });
}
function wire(c) {
  const b = parse(c, 33);
  return cat(b.subarray(1), word(b[0]));
}

// Test signer only. Public replay and receipt checking need no secret inputs.
function synthetic(i, role) {
  const d = sha('PUBLIC AURA V11 TEST ONLY / ' + role + ' / ' + i);
  const ec = createECDH(curve);
  ec.setPrivateKey(d);
  return {
    key: createPrivateKey({ format: 'jwk', key: {
      ...pointJwk(ec.getPublicKey()), d: d.toString('base64url'),
    } }),
    pub: ec.getPublicKey(undefined, 'compressed'),
  };
}
const compact = k => ({ key: k, dsaEncoding: 'ieee-p1363' });
const scalar = b => BigInt('0x'+hex(b));
function lowSign(k, digest) {
  const sig = sign('sha256', digest, compact(k));
  const s = scalar(sig.subarray(32));
  if (s > order/2n) Buffer.from((order-s).toString(16).padStart(64,'0'), 'hex').copy(sig,32);
  return sig;
}
function header() {
  const b = Buffer.alloc(30);
  b[0] = 2;
  const self = 65535;
  [63,self,30,self,224,32,self,160,self,127,self,224,32,self]
    .forEach((v,i) => b.writeUInt16LE(v, 2+2*i));
  return b;
}
const proofIx = data => ({ programAddress: verifier, accounts: [], data });
export function testProof(seat, digest) {
  assert.equal(digest.length, 32);
  const a = synthetic(seat,'credential'), b = synthetic(seat,'sensor');
  return proofIx(cat(header(), a.pub, lowSign(a.key,digest), b.pub, lowSign(b.key,digest), digest));
}
function verifyProof(data, row, digest) {
  assert.equal(data.length, 256);
  assert.deepEqual(data.subarray(0,30), header());
  assert.deepEqual(data.subarray(224), digest);
  for (const [offset,key] of [[30,row.credential],[127,row.sensor]]) {
    const pub = parse(key,33);
    assert.deepEqual(data.subarray(offset,offset+33), pub);
    const sig = data.subarray(offset+33,offset+97);
    assert.ok(scalar(sig.subarray(32)) <= order/2n);
    assert.ok(verify('sha256', digest, compact(publicKey(pub)), sig), 'Bad native signature');
  }
}
function context({program,event,observers,earned,boards}) {
  return { program: addr(program), event: addr(event), observers: observers.map(addr),
    earned: earned.map(addr), boards: boards.map(addr) };
}
function digestOf(ctx, i, data) {
  return sha(cat(...[ctx.program,ctx.event,ctx.observers[i]].map(addressBytes),data));
}
// Stable identity for the test evidence. Transport headers, clocks,
// signing keys and wrappers are not inputs to this commitment. Callers
// still need to obtain the disclosed frame to recompute the digest.
export function sampleId(raw) {
  canonical(raw); // Only plain JSON, including any transport metadata.
  assert.ok(raw && typeof raw === 'object' && !Array.isArray(raw));
  const {frame,score} = raw;
  assert.ok(typeof frame === 'string' && frame.trim().length > 0);
  assert.ok(Array.isArray(score) && score.length === 2);
  assert.ok(score.every(v => Number.isSafeInteger(v) && v >= 0));
  return sha(canonical({ frame,score }));
}

function dataOf(terms, i, row) {
  const sample = sampleId(row.raw);
  const [a,b] = row.raw.score;
  return cat(word(9),word(i),parse(terms,32),word(a),word(b),sample,
    parse(row.enrollment.head,32),parse(row.observation.head,32));
}
function record(ctx,i,row,terms) {
  const seq = terms === undefined ? 0 : 1;
  const wallet = ctx.observers[i];
  const group = Math.floor(i/3);
  const kind = seq ? 'capture-final' : 'observer-enrollment';
  const scope = { profile, event:ctx.event, program:ctx.program, wallet, seat:i };
  const registry = leaf([scope,'receipt-chain']);
  const event = {
    registry, program:ctx.program, genesis:profile, seq,
    previous:seq ? row.enrollment.head : zero, kind,
    timestamp:1800000000 + seq*60,
    nullifier:leaf([scope,'use-once',seq]),
  };
  const roster = { wallet, credential:row.credential, sensor:row.sensor, group };
  const intent = { ...scope, kind };
  const outcome = seq
    ? { terms, score:row.raw.score, sample:hex(sampleId(row.raw)), parent:event.previous }
    : { board:ctx.boards[group], earned:ctx.earned[group], jobs:[i%3,i%3+4] };
  const tally = { ...scope, ...outcome };
  return { event,intent,outcome,roster,tally };
}
function verifyLink(row,name,expected) {
  const receipt = row[name];
  const { root,path,envelope,head,tally,...event } = receipt;
  assert.deepEqual(event,expected.event);
  assert.deepEqual(tally,expected.tally);
  // Reconstruct every leaf from the independently supplied context.
  recheck({ publicKey: publicKey(parse(row.credential,33)), receipt, ...expected });
}
function inspect(bundle, expected, full=true) {
  const {ctx, rows, terms} = bundle;
  assert.deepEqual(ctx,expected);
  assert.ok(ctx.observers.length === 9 && ctx.earned.length === 3 && ctx.boards.length === 3);
  const accounts = [ctx.program,ctx.event,...ctx.observers,...ctx.earned,...ctx.boards];
  accounts.forEach(addressBytes);
  assert.equal(new Set(accounts).size, accounts.length);
  assert.equal(rows.length, 9);
  const unique = fn => assert.equal(new Set(rows.map(fn)).size, 9);
  // Opposite points on the same x-coordinate share the same admission slot.
  assert.equal(new Set(rows.flatMap(r => [r.credential.slice(2),r.sensor.slice(2)])).size,18);
  unique(r => r.enrollment.registry);
  unique(r => r.enrollment.head);
  if (full) {
    parse(terms,32);
    unique(r => r.observation.head);
    assert.equal(new Set(rows.map(r => hex(sampleId(r.raw)))).size,9,'Duplicate evidence sample');
  }
  return rows.map((row,i) => {
    verifyLink(row,'enrollment',record(ctx,i,row));
    const base = { credential:wire(row.credential), sensor:wire(row.sensor),
      enrolledHead:parse(row.enrollment.head,32), sample:sampleId(row.raw), score:[...row.raw.score] };
    if (!full) return base;
    verifyLink(row,'observation',record(ctx,i,row,terms));
    const data = dataOf(terms,i,row);
    const proof = proofIx(parse(row.precompile,256));
    verifyProof(proof.data,row,digestOf(ctx,i,data));
    return { ...base, receiptHead:parse(row.observation.head,32), data, proof };
  });
}

// The native program sees the raw evidence digest and the two receipt heads.
// Full Merkle disclosures and their Aura ID signatures are verified here.
let current;
export function enroll(keys) {
  const ctx = context(keys);
  current = JSON.parse(readFileSync(file,'utf8'));
  return inspect(current,ctx,false);
}
// A single bad upstream can reach all groups. Every recorded observation
// still carries the credential and capture signatures for its own seat.
const sharedSeats = [0,1,4,5,6];
function alternate(bundle) {
  const { shared } = bundle;
  const { rows } = history(bundle,'332233322');
  assert.equal(shared.length,sharedSeats.length);
  for (const patch of shared)
    assert.deepEqual(Object.keys(patch).sort(),['observation','precompile','raw']);
  for (const [j,i] of sharedSeats.entries()) rows[i] = { ...rows[i], ...shared[j] };
  return { ...bundle, rows };
}
const fixtureVotes = '322322322';
const scoreByVote = { 2:[3,1], 3:[1,3], 6:[2,2] };
function history(bundle, vector) {
  assert.match(vector,/^[236]{9}$/);
  return { ...bundle, rows:bundle.rows.map((row,i) => {
    const code = vector[i];
    const selected = code === fixtureVotes[i] ? row : { ...row,...bundle.other[i][code] };
    assert.deepEqual(selected.raw.score,scoreByVote[code]);
    return selected;
  }) };
}
export function observe(termsHash, variant='normal') {
  assert.equal(hex(Buffer.from(termsHash)),current.terms);
  const selected = variant === 'shared' ? alternate(current)
    : variant === 'normal' ? current : history(current,variant);
  return inspect(selected,current.ctx);
}
export function resign(seat,data) {
  return testProof(seat,digestOf(current.ctx,seat,data));
}

export function testRaw(i,variant='normal') {
  assert.ok(['normal','shared'].includes(variant));
  return structuredClone((variant==='shared' ? alternate(current) : current).rows[i].raw);
}

// Construct a fully valid second attestation of already submitted evidence.
// This is a negative test. The copied digest must not enter a second row.
export function wrappedCopy(i,fromSeat) {
  const {ctx,rows,terms} = current;
  const row = { ...rows[i], raw:{ ...testRaw(fromSeat), wrapper:'alternate-transport' } };
  const inputs = record(ctx,i,row,terms);
  row.observation = seal({ privateKey:synthetic(i,'credential').key,...inputs });
  verifyLink(row,'observation',inputs);
  const data = dataOf(terms,i,row);
  const digest = digestOf(ctx,i,data);
  const proof = testProof(i,digest);
  verifyProof(proof.data,row,digest);
  return { raw:row.raw, sample:sampleId(row.raw), receiptHead:parse(row.observation.head,32), data, proof };
}

// One erroneous upstream scoreboard showing 1–3, resampled at five
// resolutions. The pixels change, but no observer saw the real match.
const scoreboard = ['01000111','11000001','01000111','01000001','11100111'];
function renderFrame(scale) {
  const pixels = [];
  for (const row of scoreboard)
    for (let y=0;y<scale;y++)
      for (const bit of row)
        for (let x=0;x<scale;x++) pixels.push(bit==='1' ? 255 : 0);
  const header = 'P5\n' + 8*scale + ' ' + 5*scale + '\n255\n';
  return cat(Buffer.from(header),Buffer.from(pixels)).toString('base64');
}
function sharedRows(ctx,terms,rows) {
  return sharedSeats.map((i,j) => {
    const base = rows[i];
    const raw = { score:[1,3], frame:renderFrame(j+1) };
    const row = { ...base,raw };
    row.observation = seal({ privateKey:synthetic(i,'credential').key,...record(ctx,i,row,terms) });
    row.precompile = hex(testProof(i,digestOf(ctx,i,dataOf(terms,i,row))).data);
    return { raw,observation:row.observation,precompile:row.precompile };
  });
}
function generate(keys, termsHash) {
  const ctx = context(keys);
  const terms = hex(Buffer.from(termsHash));
  const rows = ctx.observers.map((_,i) => {
    const { key:privateKey, pub } = synthetic(i,'credential');
    const row = {
      credential:hex(pub), sensor:hex(synthetic(i,'sensor').pub),
      raw:{ score:scoreByVote[fixtureVotes[i]], frame:'simulated-final-frame-' + i },
    };
    row.enrollment = seal({ privateKey,...record(ctx,i,row) });
    row.observation = seal({ privateKey,...record(ctx,i,row,terms) });
    row.precompile = hex(testProof(i,digestOf(ctx,i,dataOf(terms,i,row))).data);
    return row;
  });
  // A second, mutually exclusive bank history with one faulty upstream.
  const shared = sharedRows(ctx,terms,rows);
  // Mutually exclusive alternate histories, never multiple observations
  // by the same observer in one market. One signed sample per outcome.
  const other = rows.map((base,i) => {
    const alternatives = {};
    for (const code of Object.keys(scoreByVote)) {
      if (fixtureVotes[i] === code) continue;
      const raw = { score:scoreByVote[code], frame:'alternate-frame-' + i + '-' + code };
      const row = { ...base, raw };
      row.observation = seal({ privateKey:synthetic(i,'credential').key,...record(ctx,i,row,terms) });
      row.precompile = hex(testProof(i,digestOf(ctx,i,dataOf(terms,i,row))).data);
      alternatives[code] = { raw,observation:row.observation,precompile:row.precompile };
    }
    return alternatives;
  });
  const bundle = {ctx,terms,rows,shared,other};
  inspect(alternate(bundle),ctx);
  inspect(bundle,ctx);
  return bundle;
}

// Offline diagnostic for this fixture's P5 subset only. A non-image has
// no comparable fingerprint. Every pixel in each replicated block must
// agree. Equal normalized bytes alone cannot establish a common operator.
function frameHash(frame) {
  const bytes = Buffer.from(frame,'base64');
  if (bytes.toString('base64') !== frame || bytes.toString('latin1',0,2) !== 'P5') return null;
  const header = /^P5\n([1-9]\d?) ([1-9]\d?)\n255\n/.exec(bytes.toString('latin1',0,24));
  assert.ok(header,'Unsupported P5 header');
  const width = Number(header[1]), height = Number(header[2]);
  const scale = width / 8;
  assert.ok(Number.isInteger(scale) && height === 5*scale,'Invalid P5 dimensions');
  const pixels = bytes.subarray(header[0].length);
  assert.equal(pixels.length,width*height,'Wrong P5 payload length');
  const base = Buffer.alloc(40);
  for (let y=0;y<height;y++) {
    for (let x=0;x<width;x++) {
      const i = Math.floor(y/scale)*8 + Math.floor(x/scale);
      const value = pixels[y*width+x];
      if (x%scale === 0 && y%scale === 0) base[i] = value;
      else assert.equal(value,base[i],'Inexact replicated block');
    }
  }
  return hex(sha(base));
}

function matchingFrames(frames) {
  const groups = new Map();
  frames.forEach((frame,index) => {
    const hash = frameHash(frame);
    if (hash === null) return;
    if (!groups.has(hash)) groups.set(hash,[]);
    groups.get(hash).push(index);
  });
  return [...groups].filter(([,indices]) => indices.length > 1);
}

// A fixture is a published transcript, not an independent trust anchor.
// The bank additionally pins the exact addresses, admissions and terms.
function audit(bundle) {
  const normal = inspect(bundle,bundle.ctx);
  assert.equal(bundle.other.length,9);
  for (const [i,alternatives] of bundle.other.entries()) {
    assert.deepEqual(Object.keys(alternatives),Object.keys(scoreByVote).filter(k => k !== fixtureVotes[i]));
    for (const patch of Object.values(alternatives))
      assert.deepEqual(Object.keys(patch).sort(),['observation','precompile','raw']);
  }
  for (const k of Object.keys(scoreByVote)) inspect(history(bundle,k.repeat(9)),bundle.ctx);
  const other = alternate(bundle);
  const shared = inspect(other,bundle.ctx);
  const frames = other.rows.map(r => r.raw.frame);
  const matches = matchingFrames(frames);
  assert.equal(matches.length,1);
  const [[commonFrameHash,commonFrameSeats]] = matches;
  assert.deepEqual(commonFrameSeats,[0,1,4,5,6]);
  assert.equal(new Set(commonFrameSeats.map(i=>hex(shared[i].sample))).size,5);
  assert.equal(new Set(commonFrameSeats.map(i=>frames[i])).size,5);
  assert.deepEqual(matchingFrames(bundle.rows.map(r=>r.raw.frame)),[]);
  // A changed native pixel changes the hash. A changed copy in an
  // enlarged frame violates the exact replication rule.
  const changed = Buffer.from(frames[0],'base64');
  changed[changed.length-1] ^= 255;
  assert.notEqual(frameHash(changed.toString('base64')),commonFrameHash);
  const broken = Buffer.from(frames[1],'base64');
  broken[broken.length-1] ^= 255;
  assert.throws(() => frameHash(broken.toString('base64')),/Inexact replicated block/);
  const malformed = Buffer.from(frames[0],'base64');
  malformed[3] = '9'.charCodeAt(0);
  assert.throws(() => frameHash(malformed.toString('base64')),/Invalid P5 dimensions/);
  const wrapped = structuredClone(bundle);
  const raw = wrapped.rows[0].raw;
  raw.wrapper = { path:'relay-a',sequence:57 };
  raw.transport = 'first';
  assert.deepEqual(sampleId(raw),normal[0].sample);
  assert.deepEqual(inspect(wrapped,bundle.ctx),normal);
  wrapped.rows[1].raw = { ...raw, wrapper:{ path:'relay-b' },transport:'second' };
  assert.throws(() => inspect(wrapped,bundle.ctx),/Duplicate evidence sample/);
  const invalid = [{frame:42},{frame:''},{score:'1,3'},{score:[1,3,0]},
    {score:[1,-1]},{score:[3,1.25]},{score:[1,'3']}];
  for (const patch of invalid) assert.throws(() => sampleId({ ...raw,...patch }));
  for (let i=0;i<9;i++) {
    assert.deepEqual(normal[i].score,scoreByVote[fixtureVotes[i]]);
    assert.deepEqual(shared[i].score,sharedSeats.includes(i) ? [1,3] : [3,1]);
    assert.deepEqual(normal[i].enrolledHead,shared[i].enrolledHead);
  }
  const admission = leaf({ ctx:bundle.ctx,terms:bundle.terms,
    seats:bundle.rows.map(r => [r.credential,r.sensor,r.enrollment.head]) });
  const flip = (text,at=0) => {
    const b = Buffer.from(text,'hex');
    b[at] ^= 1;
    return hex(b);
  };
  const changes = [
    (r,s,x) => { x.terms = flip(x.terms); },
    (r,s,x) => { x.ctx.event = x.ctx.boards[0]; },
    (r,s,x) => { x.ctx.earned.reverse(); },
    (r,s,x) => { x.ctx.observers.reverse(); },
    (r,s) => { r.credential = s.credential; },
    r => { [r.credential,r.sensor] = [r.sensor,r.credential]; },
    (r,s) => { r.sensor = s.sensor; },
    (r,s) => { r.enrollment = s.enrollment; },
    r => { r.enrollment.tally.jobs[0]++; },
    r => { r.observation.previous = zero; },
    r => { r.observation.seq = 0; },
    r => { r.observation.head = flip(r.observation.head); },
    r => { r.observation.path[0] = flip(r.observation.path[0]); },
    r => { r.observation.envelope.signature = 'AA=='; },
    r => { r.raw.score.reverse(); },
    r => { r.raw.frame += '-changed'; },
    (r,s) => { r.raw = s.raw; },
    (r,s) => { r.observation = s.observation; },
    (r,s) => { r.precompile = s.precompile; },
    ...[4,30,63,127,160,224].map(pos => r => { r.precompile = flip(r.precompile,pos); }),
  ];
  for (const change of changes) {
    const x = structuredClone(bundle);
    change(x.rows[0],x.rows[1],x);
    assert.throws(() => inspect(x,bundle.ctx));
  }
  // Alter individual fields while keeping the original native signatures.
  const offsets = [0,8,16,48,56,64,96,128];
  for (const pos of offsets) {
    const {data,proof} = normal[0];
    const changed = Buffer.from(data);
    changed[pos] ^= 1;
    assert.throws(() => verifyProof(proof.data,bundle.rows[0],digestOf(bundle.ctx,0,changed)));
  }
  return { admission, terms:bundle.terms, seats:9, p256Keys:18, enrollments:9,
    observationReceipts:32, compactEndorsements:64,
    rejected:changes.length + offsets.length, rejectedSampleFormats:invalid.length,
    wrapperStable:true, duplicateWrapperRejected:true, sharedUpstreams:1, distinctFrames:5,
    commonFrameSeats, commonFrameHash, changedPixelDistinct:true,
    inexactReplicationRejected:true, badDimensionsRejected:true };
}

// Reconstruct the nine accepted observations from the external
// disclosures and compare *all* event and journal bytes with the bank.
// This audits a particular LiteSVM snapshot, not its inclusion on a chain.
function witnessCheck(bundle,witness) {
  const doc = JSON.parse(witness.termsDocument);
  const terms = sha(witness.termsDocument);
  assert.equal(hex(terms),bundle.terms);
  const ctx = { program:doc.program, event:doc.event, observers:doc.seats.map(x=>x.observer),
    earned:doc.records, boards:doc.boards };
  const rows = inspect(bundle,ctx);
  const program = addressBytes(ctx.program), event = addressBytes(ctx.event);
  assert.equal(witness.program,hex(program));
  assert.equal(witness.event,hex(event));
  assert.equal(witness.journal,hex(addressBytes(doc.journal)));
  assert.equal(witness.slot,1040);
  assert.equal(witness.journalLamports,11866880);
  assert.equal(witness.eventLamports,4064000);
  assert.equal(witness.marketLamports,8365440);
  const market = parse(witness.marketData,1184);
  const ordered = cat(...ctx.observers.map(addressBytes));
  const header = cat(word(9),event,word(9));
  const slots = [39,39,39,39,39,39,39,39,1040];
  const fixed = rows.map((r,i) => {
    const group = Math.floor(i/3);
    assert.deepEqual(doc.seats[i],{ observer:ctx.observers[i], group, jobs:[i%3,i%3+4] });
    return cat(r.credential,r.sensor,r.enrolledHead,
      addressBytes(ctx.earned[group]),addressBytes(ctx.boards[group]));
  });
  const roster = sha(cat(ordered,header,...fixed.map(f => cat(f,Buffer.alloc(64)))));
  const journal = cat(header,...rows.map((r,i) =>
    cat(fixed[i],slots[i] ? cat(r.sample,r.receiptHead) : Buffer.alloc(64))));
  assert.equal(witness.journalData,hex(journal),'Mismatched registration or observation heads');
  const evidence = cat(word(8),word(1),terms,roster,word(10),word(40),ordered,...rows.map((r,i)=>{
    const [a,b] = r.score;
    return slots[i] ? cat(word(a>b ? 2 : a<b ? 3 : 6),word(a),word(b),word(slots[i])) : Buffer.alloc(32);
  }));
  assert.equal(witness.eventData,hex(evidence),'Mismatched sealed observations');

  // The V11 profile keeps the V8 market ABI. Recreate the opening PDA
  // with the actual account keys and fixed bump, then the advisory fields.
  const words = (...ns) => cat(...ns.map(word));
  const yesAndNo = market.subarray(56,120);
  const nonceAndPublishers = market.subarray(152,280);
  const reviewers = market.subarray(448,544);
  const sources = market.subarray(952,1048);
  const fields = words(1,5,10,20,120000,280000);
  const deadlines = words(30,40);
  const reserve = word(650240);
  const opening = cat(fields,terms,nonceAndPublishers,deadlines,reviewers,reserve,sources,event,roster);
  assert.equal(opening.length,488);
  const seed = sha(cat(opening,yesAndNo));
  const address = sha(cat(Buffer.from('AUR8'),seed,Buffer.of(255),program,Buffer.from('ProgramDerivedAddress')));
  assert.equal(witness.market,hex(address),'Opening seed or market key changed');
  const allegation = sha(cat(terms,words(0,9)));
  const challenge = sha(cat(terms,words(8,2)));
  const triple = block => cat(block,block,block);
  const expected = cat(fields,word(0),yesAndNo,terms,nonceAndPublishers,word(8),
    triple(cat(words(3,10),allegation)),deadlines,reviewers,
    words(2,20),challenge,yesAndNo.subarray(0,32),Buffer.alloc(160),
    triple(cat(words(3,30),allegation)),reserve,words(0,0),sources,triple(words(1,0,9)),event,roster);
  assert.deepEqual(market,expected,'Market terms or recorded evidence changed');
  return { journal:hex(sha(journal)), event:hex(sha(evidence)), market:hex(sha(expected)), roster:hex(roster) };
}

function auditWitness(bundle,path) {
  const witness = JSON.parse(readFileSync(path,'utf8'));
  const digests = witnessCheck(bundle,witness);
  const amendments = [
    ['journalData',8], ['journalData',48+40], ['journalData',48+80], ['journalData',48+112],
    ['journalData',48+176], ['journalData',48+208], ['journalData',48+8*240+176],
    ['eventData',48], ['eventData',384+8], ['eventData',384+8*32+24],
    ['marketData',120], ['marketData',544], ['marketData',1152],
  ];
  for (const [key,pos] of amendments) {
    const bytes = Buffer.from(witness[key],'hex');
    bytes[pos] ^= 1;
    assert.throws(() => witnessCheck(bundle,{...witness,[key]:hex(bytes)}));
  }
  return { digests, posted:9, late:1, rejectedWitnessChanges:amendments.length };
}

if (process.argv[1] && import.meta.url === pathToFileURL(process.argv[1]).href) {
  if (process.argv[2] === '--generate') {
    // ECDSA signatures use fresh randomness. Issuing a new fixture changes
    // the proof heads and market commitment. Replays use the archived file.
    const params = await import('./params.mjs');
    const example = generate(params,params.termsHash);
    writeFileSync(file,canonical(example)+'\n',{ flag:'wx' });
  }
  const input = readFileSync(file,'utf8');
  const blob = JSON.parse(input);
  assert.equal(input,canonical(blob)+'\n');
  const checks = audit(blob);
  if (process.argv[2] === '--witness') {
    assert.equal(process.argv.length,4,'Expected --witness <snapshot.json>');
    checks.witness = auditWitness(blob,process.argv[3]);
  } else {
    assert.ok(!process.argv[2] || process.argv[2] === '--generate','Unknown option');
  }
  console.log(JSON.stringify(checks));
}
