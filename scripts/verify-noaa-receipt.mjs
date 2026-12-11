import { createReadStream } from 'node:fs';
import { Readable } from 'node:stream';
import { parseArgs } from 'node:util';
import { noaaReceiptLimit, verifyNoaaReceipt } from '../pilot/aura-noaa-receipt.mjs';
import { readUpcomingBytes } from '../pilot/aura-upcoming-evidence.mjs';

const fingerprint = /^[a-f0-9]{64}$/;

async function readReceipt(input, expectedSha256) {
  if (!/^[a-z][a-z0-9+.-]*:\/\//i.test(input)) {
    const body = Readable.toWeb(createReadStream(input));
    return { bytes: await readUpcomingBytes(new Response(body), noaaReceiptLimit), expectedSha256 };
  }

  const url = new URL(input);
  if (url.protocol !== 'https:' || url.username || url.password) {
    throw new Error('Use an HTTPS receipt URL without credentials.');
  }
  if (url.hash) {
    const pinned = /^#sha256=([a-f0-9]{64})$/.exec(url.hash)?.[1];
    if (!pinned || (expectedSha256 && expectedSha256 !== pinned)) {
      throw new Error('The URL fingerprint is invalid or differs from --sha256.');
    }
    expectedSha256 = pinned;
  }
  if (!expectedSha256) throw new Error('Remote receipts require a SHA-256 from the share link or --sha256.');
  url.hash = '';
  const response = await fetch(url, { redirect: 'error', signal: AbortSignal.timeout(12_000) });
  if (!response.ok) throw new Error(`Receipt download failed with HTTP ${response.status}.`);
  return { bytes: await readUpcomingBytes(response, noaaReceiptLimit), expectedSha256 };
}

try {
  const { positionals: [input, ...extra], values } = parseArgs({
    allowPositionals: true,
    options: { sha256: { type: 'string' }, 'terms-sha256': { type: 'string' } },
  });
  if (!input || extra.length) {
    throw new Error('Usage: node verify.mjs <receipt-file-or-https-url> [--sha256 HASH] [--terms-sha256 HASH]');
  }
  for (const value of Object.values(values)) {
    if (!fingerprint.test(value)) throw new Error('Expected a 64-character lowercase SHA-256.');
  }
  const { bytes, expectedSha256 } = await readReceipt(input, values.sha256);
  const result = await verifyNoaaReceipt(bytes, { expectedSha256, expectedTermsSha256: values['terms-sha256'] });
  console.log(JSON.stringify(result));
} catch (error) {
  console.error(`Aura receipt: ${error.message}`);
  process.exitCode = 1;
}
