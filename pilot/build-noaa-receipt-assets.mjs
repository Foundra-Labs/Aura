import { readFile } from 'node:fs/promises';
import { fileURLToPath } from 'node:url';
import { build } from 'esbuild';
import { createHistoricalNoaaReceipt, historicalNoaaReceiptId, noaaReceiptPath } from './aura-noaa-receipt.mjs';

export async function buildNoaaReceiptAssets() {
  const raw = await readFile(new URL('../fixtures/aura-board-replay/noaa-sandy-battery-water-level.json', import.meta.url));
  const [receipt, verifier] = await Promise.all([
    createHistoricalNoaaReceipt(raw),
    build({
      absWorkingDir: fileURLToPath(new URL('../', import.meta.url)),
      entryPoints: [fileURLToPath(new URL('../scripts/verify-noaa-receipt.mjs', import.meta.url))],
      bundle: true,
      platform: 'node',
      format: 'esm',
      target: 'node24',
      legalComments: 'eof',
      write: false,
    }),
  ]);
  return [
    [noaaReceiptPath(historicalNoaaReceiptId), 'application/json', JSON.stringify(receipt, null, 2) + '\n'],
    ['/receipts/verify.mjs', 'text/javascript', verifier.outputFiles[0].contents],
  ];
}
