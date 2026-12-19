// SPDX-License-Identifier: MIT
import {simulate} from './simulate.mjs';
import {cases,sample} from './cases.mjs';
import assert from 'node:assert/strict';
const patterns=process.argv.length>2?process.argv.slice(2):cases.slice(0,9).map(([pattern])=>pattern);
for(const pattern of patterns) {
  const {expected}=sample(pattern);
  const words=Array.from(pattern,c=>({'-':0,Y:2,N:3,T:6})[c]);
  const result=await simulate(words);
  assert.deepEqual([result.nine,result.twelve],expected);
  console.log(pattern,result);
  if (patterns.length>1) await new Promise(resolve=>setTimeout(resolve,1200));
}
