import { build } from 'esbuild';
import { fileURLToPath } from 'node:url';

// The browser assertion package expects window.isSecureContext. Select Solana's
// workerd export for crypto checks, while keeping Node filesystem and RPC
// dependencies out of the rest of Kit. Neutral avoids browser-field remapping.
await build({
  entryPoints: ['pilot/aura-market-worker.mjs'],
  bundle: true,
  minify: true,
  format: 'esm',
  platform: 'neutral',
  conditions: ['browser'],
  alias: { '@solana/assertions': fileURLToPath(import.meta.resolve('@solana/assertions')) },
  target: 'es2022',
  outfile: 'build/direct-site/_worker.js',
});
