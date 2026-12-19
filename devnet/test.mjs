// SPDX-License-Identifier: MIT
import assert from 'node:assert/strict';
import {readFileSync} from 'node:fs';
import * as sdk from '@solana/kit';
import {LiteSVM,FailedTransactionMetadata} from 'litesvm';
import {programAddress,cases,sample,check} from './cases.mjs';
const vm=new LiteSVM();
vm.addProgram(programAddress,readFileSync(new URL('../build/aura-v11-lab.so',import.meta.url)));
const payer=await sdk.generateKeyPairSigner();
vm.airdrop(payer.address,200000000n);
async function run(data,expected,accounts=[]) {
  const tx=await sdk.pipe(sdk.createTransactionMessage({version:0}),
    m=>sdk.setTransactionMessageFeePayerSigner(payer,m),
    m=>vm.setTransactionMessageLifetimeUsingLatestBlockhash(m),
    m=>sdk.appendTransactionMessageInstructions([{programAddress,accounts,data}],m),
    sdk.signTransactionMessageWithSigners);
  const result=vm.simulateTransaction(tx);
  if(!expected) {assert(result instanceof FailedTransactionMetadata);return}
  assert(!(result instanceof FailedTransactionMetadata),result.toString());
  const out=result.meta().returnData();
  assert.equal(sdk.getAddressDecoder().decode(out.programId()),programAddress);
  check(out.data(),expected);
}
for(const [pattern,nine,twelve] of cases) {
  const {data,expected}=sample(pattern);
  assert.deepEqual(expected,[nine,twelve],pattern);
  await run(data,expected);
}
const {data}=sample('YYYYYYNNNNNN');
await run(data.subarray(1));
await run(Buffer.concat([data,Buffer.of(0)]));
await run(data,null,[{address:payer.address,role:sdk.AccountRole.READONLY}]);
for(const offset of [0,472,504,536,568,600,632,664,696,728,736,744,752]){
  const copy=Buffer.from(data); copy[offset+7]=1; await run(copy);
}
let seed=0x41555241;
for(let i=0;i<2048;i++){
  seed=(Math.imul(seed,1664525)+1013904223)>>>0;
  const {data,expected}=sample(Array.from({length:12},(_,j)=>'-YNT'[(seed>>>(2*j+8))&3]).join(''));
  await run(data,expected);
}
console.log('LiteSVM passed 12 reference cases, 2048 deterministic samples and 16 rejections.');
