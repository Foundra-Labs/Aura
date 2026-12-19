// SPDX-License-Identifier: MIT
import {evaluate} from '../proof/five/grid.mjs';
import {evaluateReserves} from '../examples/reserve.mjs';
import assert from 'node:assert/strict';
export const programAddress = 'E3gRw5bkAoQ2CntJy6hnBVHr2HZ6UGqbjH6LmCTUsAct';
export const cases = [
  ['NNYYNNNY----',0,0], ['NNYYNNNY-YY-',0,0], ['NNYYNNNY-YYY',0,2],
  ['NNYYNNNYYYY-',0,2], ['TTTNNYNYY---',0,6], ['YNTYNTYYN---',2,2],
  ['YYYYYYNNNNN-',0,0], ['YYYYYYNNNNNN',0,3], ['NNYNNYNNY---',3,3],
  ['------------',0,0], ['TTTTTTTTTTTT',6,6], ['TNYTNYTNYTNY',0,0],
];
export function sample(pattern) {
  assert.match(pattern,/^[YNT-]{12}$/);
  const words = Array.from(pattern, c=>({'-':0,Y:2,N:3,T:6})[c]);
  const data = Buffer.alloc(760);
  data[0]=11;
  words.forEach((v,i)=>{data[i<9?472+32*i:736+8*(i-9)]=v});
  const primary=words.slice(0,9);
  const expected=[evaluate(primary).result,evaluateReserves(primary,words.slice(9)).result];
  return {data, expected};
}
export function check(raw, expected) {
  const bytes=Buffer.from(raw);
  assert(bytes.length>=17 && bytes.length<=24);
  const ref=Buffer.alloc(24);
  ref[0]=expected[0]; ref[8]=expected[1]; ref[16]=11;
  assert.deepEqual(bytes,ref.subarray(0,bytes.length));
}
