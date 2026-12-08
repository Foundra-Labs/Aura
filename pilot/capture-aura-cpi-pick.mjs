import { mkdir, open, rmdir, unlink, writeFile } from 'node:fs/promises';
import { join } from 'node:path';
import { pathToFileURL } from 'node:url';
import {
  cpiPickArchiveLimit, cpiPickRule, createCpiPickManifest, replayCpiPick, validateCpiPickCaptureTime,
} from './aura-cpi-pick.mjs';

async function readBounded(stream, limit) {
  if (!stream) throw new Error('The CPI evidence body is unavailable.');
  const chunks = [];
  let length = 0;
  for await (const chunk of stream) {
    length += chunk.byteLength;
    if (length > limit) throw new Error('The CPI evidence exceeded its byte limit.');
    chunks.push(chunk);
  }
  if (length === 0) throw new Error('The CPI evidence body is empty.');
  return Buffer.concat(chunks, length);
}

export async function captureCpiPick({ fetcher = fetch, now = () => new Date() } = {}) {
  validateCpiPickCaptureTime(now().toISOString());
  const response = await fetcher(cpiPickRule.sourceUrl, {
    redirect: 'manual',
    headers: { accept: 'text/html', 'accept-encoding': 'identity' },
    signal: AbortSignal.timeout(15_000),
  });
  const contentType = response.headers.get('content-type')?.split(';')[0].trim().toLowerCase();
  if (response.redirected || (response.url && response.url !== cpiPickRule.sourceUrl) ||
      response.status !== 200 || contentType !== 'text/html') {
    await response.body?.cancel().catch(() => {});
    throw new Error(`Unexpected BLS CPI archive response (HTTP ${response.status}).`);
  }
  const bytes = await readBounded(response.body, cpiPickArchiveLimit);
  const manifest = await createCpiPickManifest(bytes, now().toISOString());
  return { bytes, manifest };
}

export async function saveCpiPickCapture(directory, options) {
  if (typeof directory !== 'string' || directory.length === 0) throw new Error('Specify a new CPI capture directory.');
  await mkdir(directory, { mode: 0o700 });
  const archivePath = join(directory, 'source.html');
  const manifestPath = join(directory, 'manifest.json');
  const fileOptions = { flag: 'wx', mode: 0o444 };
  try {
    const { bytes, manifest } = await captureCpiPick(options);
    await writeFile(archivePath, bytes, fileOptions);
    await writeFile(manifestPath, `${JSON.stringify(manifest, null, 2)}\n`, fileOptions);
    return manifest;
  } catch (error) {
    await Promise.allSettled([unlink(archivePath), unlink(manifestPath)]);
    await rmdir(directory).catch(() => {});
    throw error;
  }
}

async function readEvidenceFile(path, limit) {
  const file = await open(path, 'r');
  try {
    const stats = await file.stat();
    if (!stats.isFile() || stats.size === 0 || stats.size > limit) {
      throw new Error('Provide a regular CPI evidence file within its byte limit.');
    }
    return await readBounded(file.createReadStream({ autoClose: false, end: limit }), limit);
  } finally {
    await file.close();
  }
}

export async function replaySavedCpiPick(directory) {
  const [rawBytes, manifestBytes] = await Promise.all([
    readEvidenceFile(join(directory, 'source.html'), cpiPickArchiveLimit),
    readEvidenceFile(join(directory, 'manifest.json'), 8 * 1024),
  ]);
  const manifest = JSON.parse(new TextDecoder('utf-8', { fatal: true }).decode(manifestBytes));
  return replayCpiPick(rawBytes, manifest);
}

async function main(args) {
  if (args.length === 2 && args[0] === '--replay') {
    console.log(JSON.stringify(await replaySavedCpiPick(args[1]), null, 2));
    return;
  }
  if (args.length === 1 && !args[0].startsWith('-')) {
    console.log(JSON.stringify(await saveCpiPickCapture(args[0]), null, 2));
    return;
  }
  throw new Error('Usage: node --use-env-proxy pilot/capture-aura-cpi-pick.mjs NEW_DIR\n' +
    'Replay: node pilot/capture-aura-cpi-pick.mjs --replay CAPTURE_DIR');
}

if (process.argv[1] && pathToFileURL(process.argv[1]).href === import.meta.url) {
  await main(process.argv.slice(2)).catch(error => {
    console.error(error.message);
    process.exitCode = 1;
  });
}
