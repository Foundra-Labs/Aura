// SPDX-License-Identifier: MIT
import {readFileSync} from 'node:fs';
import {createHash} from 'node:crypto';
import assert from 'node:assert/strict';
import {getBase58Encoder} from '@solana/kit';
import {programAddress,sample,check} from './cases.mjs';
import {setTimeout as wait} from 'node:timers/promises';
const report=JSON.parse(readFileSync(new URL('./receipts.json',import.meta.url)));
assert.equal(report.programAddress,programAddress);
const elf=readFileSync(new URL('../build/aura-v11-lab.so',import.meta.url));
assert.equal(createHash('sha256').update(elf).digest('hex'),report.sha256);
const rpc=async (method,params=[])=>{
  const response=await fetch('https://api.devnet.solana.com',{
    method:'POST',redirect:'error',headers:{'Content-Type':'application/json'},
    body:JSON.stringify({jsonrpc:'2.0',id:1,method,params}),signal:AbortSignal.timeout(15000)});
  assert(response.ok,'Devnet RPC HTTP '+response.status);
  const answer=await response.json();
  assert(answer.result,'Devnet history unavailable for '+method);
  return answer.result;
};
assert.equal(await rpc('getGenesisHash'),'EtWTRABZaYq6iMfeYKouRu166VU2xqa1wcaWoxPkrZBG');
assert.equal(new Set(report.receipts.map(r=>r.signature)).size,7);
for(const r of report.receipts){
  const {slot,meta,transaction}=await rpc('getTransaction',[r.signature,
    {commitment:'finalized',encoding:'json',maxSupportedTransactionVersion:0}]);
  const {data,expected}=sample(r.pattern);
  assert.deepEqual(expected,[r.nine,r.twelve]);
  assert.equal(slot,r.slot);
  assert.equal(transaction.signatures[0],r.signature);
  const {instructions,accountKeys}=transaction.message;
  assert.equal(instructions.length,1);
  assert.equal(accountKeys[instructions[0].programIdIndex],programAddress);
  assert.deepEqual(instructions[0].accounts,[]);
  assert.deepEqual(Buffer.from(getBase58Encoder().encode(instructions[0].data)),data);
  assert.equal(meta.err,null);
  assert.equal(meta.computeUnitsConsumed,r.computeUnits);
  assert.equal(meta.returnData.programId,programAddress);
  check(Buffer.from(meta.returnData.data[0],'base64'),expected);
  assert.equal(meta.fee,r.fee);
  assert.equal(meta.preBalances[0]-meta.postBalances[0],meta.fee);
  assert.deepEqual(meta.preBalances.slice(1),meta.postBalances.slice(1));
  console.log(slot,r.pattern,...expected);
  await wait(850);
}
