import assert from 'node:assert/strict';
import { createHash } from 'node:crypto';
import { readFile } from 'node:fs/promises';
import { PROOF_MARKET_BINARY_SHA256, PROOF_MARKET_PROGRAM } from './pilot/aura-market-deployment.js';

const [code, toolchain, manifest] = await Promise.all([
  readFile(new URL('./build/aura-proof-market.so', import.meta.url)),
  readFile(new URL('./lean-toolchain', import.meta.url), 'utf8'),
  readFile(new URL('./lake-manifest.json', import.meta.url), 'utf8').then(JSON.parse),
]);
const leanSvm = manifest.packages.find(pkg => pkg.type === 'git' && pkg.url === 'https://github.com/aeyakovenko/lean-svm.git');
assert.match(leanSvm?.rev ?? '', /^[a-f0-9]{40}$/, 'Pin LeanSVM to an exact compiler revision.');
assert.equal(leanSvm.inputRev, leanSvm.rev, 'Use the resolved LeanSVM SHA as the configured compiler pin.');
const binarySha256 = createHash('sha256').update(code).digest('hex');
assert.equal(binarySha256, PROOF_MARKET_BINARY_SHA256, 'The built program differs from the pinned Aura devnet deployment.');

console.log(JSON.stringify({
  format: 'foundra-aura/build-verification/v1',
  network: 'solana:devnet',
  program: PROOF_MARKET_PROGRAM,
  entrypoint: 'Foundra.AuraProofMarket.entrypoint',
  leanToolchain: toolchain.trim(),
  leanSvmRevision: leanSvm.rev,
  binaryBytes: code.length,
  binarySha256,
}, null, 2));
