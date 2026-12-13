import assert from 'node:assert/strict';
import { execFileSync } from 'node:child_process';
import { createHash } from 'node:crypto';
import { mkdir, mkdtemp, readFile, rm, writeFile } from 'node:fs/promises';
import { tmpdir } from 'node:os';
import { dirname, join } from 'node:path';
import { fileURLToPath } from 'node:url';
import { gzipSync } from 'node:zlib';
import { build } from 'esbuild';
import { PROOF_MARKET_BINARY_SHA256 } from '../pilot/aura-market-deployment.js';

const root = new URL('../', import.meta.url);
const artifact = 'aura-noaa-correction-v2.tgz';
const entry = 'scripts/verify-noaa-correction.mjs';
const sha256 = bytes => createHash('sha256').update(bytes).digest('hex');
const json = data => JSON.stringify(data, null, 2) + '\n';
const lock = JSON.parse(await readFile(new URL('package-lock.json', root), 'utf8'));
const dependencies = Object.fromEntries(['@solana/kit', 'litesvm'].map(name =>
  [name, lock.packages['node_modules/' + name].version]));
const manifest = {
  name: 'foundra-aura-noaa-correction',
  version: '2.0.0',
  description: 'Replay Aura’s synthetic NOAA correction wager locally with test SOL.',
  type: 'module',
  bin: { 'aura-noaa-correction': 'bin/replay.mjs' },
  license: 'MIT',
  engines: { node: '>=24' },
  os: ['darwin', 'linux'],
  cpu: ['arm64', 'x64'],
  dependencies,
};

const { name, version, license, bin, engines, os, cpu } = manifest;
const packages = { '': { name, version, license, bin, engines, os, cpu, dependencies } };
function pin(name) {
  const key = 'node_modules/' + name;
  if (packages[key]) return;
  const { dev, ...entry } = lock.packages[key] ?? {};
  assert.ok(entry.integrity && entry.resolved?.startsWith('https://registry.npmjs.org/'), `Unpinned package: ${name}`);
  packages[key] = entry;
  for (const child of Object.keys({ ...entry.dependencies, ...entry.optionalDependencies, ...entry.peerDependencies })) {
    if (entry.peerDependenciesMeta?.[child]?.optional && !lock.packages['node_modules/' + child]) continue;
    pin(child);
  }
}
Object.keys(dependencies).forEach(pin);

const elf = await readFile(new URL('build/aura-proof-market.so', root));
assert.equal(sha256(elf), PROOF_MARKET_BINARY_SHA256, 'Build the certified Aura market program before packaging.');
const bundle = await build({
  absWorkingDir: fileURLToPath(root), entryPoints: [entry], bundle: true, packages: 'external',
  platform: 'node', format: 'esm', target: 'node24', legalComments: 'eof', write: false,
});
const files = new Map([
  ['package.json', json(manifest)],
  ['npm-shrinkwrap.json', json({ name, version, lockfileVersion: 3, requires: true,
    packages: Object.fromEntries(Object.entries(packages).sort(([a], [b]) => a < b ? -1 : a > b ? 1 : 0)) })],
  ['bin/replay.mjs', '#!/usr/bin/env node\nimport "../scripts/verify-noaa-correction.mjs";\n'],
  [entry, bundle.outputFiles[0].contents],
  ['build/aura-proof-market.so', elf],
]);
for (const path of ['LICENSE', 'THIRD-PARTY-NOTICES.txt',
  'fixtures/noaa-correction/original.json', 'fixtures/noaa-correction/correction.json']) {
  files.set(path, await readFile(new URL(path, root)));
}

const scratch = await mkdtemp(join(tmpdir(), 'aura-package-noaa-'));
try {
  for (const [path, bytes] of files) {
    const destination = join(scratch, 'package', path);
    await mkdir(dirname(destination), { recursive: true, mode: 0o755 });
    await writeFile(destination, bytes, { mode: path === 'bin/replay.mjs' ? 0o755 : 0o644 });
  }
  const tar = execFileSync('tar', ['--format=ustar', '--owner=0', '--group=0', '--numeric-owner', '--sort=name', '--mode=go-w,a+rX',
    '--mtime=@0', '-cf', '-', '-C', scratch, 'package']);
  const bytes = gzipSync(tar, { level: 9 });
  const output = new URL('../fixtures/noaa-correction/', import.meta.url);
  const checksum = `${sha256(bytes)}  ${artifact}\n`;
  const check = process.argv[2] === '--check';
  assert.ok(process.argv.length === (check ? 3 : 2), 'Usage: node scripts/package-noaa-correction.mjs [--check]');
  for (const [name, data] of [[artifact, bytes], [artifact + '.sha256', Buffer.from(checksum)]]) {
    const path = new URL(name, output);
    if (check) assert.ok((await readFile(path)).equals(data), `Rebuild the published ${name}.`);
    else await writeFile(path, data);
  }
  console.log(checksum.trimEnd());
} finally {
  await rm(scratch, { recursive: true, force: true });
}
