import { mkdir, open, rmdir, unlink, writeFile } from 'node:fs/promises';
import { join } from 'node:path';

async function readBounded(stream, limit) {
  if (!stream) throw new Error('The evidence body is unavailable.');
  const chunks = [];
  let length = 0;
  for await (const chunk of stream) {
    length += chunk.byteLength;
    if (length > limit) throw new Error('The evidence exceeded its byte limit.');
    chunks.push(chunk);
  }
  if (length === 0) throw new Error('The evidence body is empty.');
  return Buffer.concat(chunks, length);
}

async function readEvidenceFile(path, limit) {
  const file = await open(path, 'r');
  try {
    const stats = await file.stat();
    if (!stats.isFile() || stats.size === 0 || stats.size > limit) {
      throw new Error('Provide a regular evidence file within its byte limit.');
    }
    return await readBounded(file.createReadStream({ autoClose: false, end: limit }), limit);
  } finally {
    await file.close();
  }
}

export function createPickCapture({ label, sourceUrl, archiveLimit, validateCaptureTime, createManifest, replay }) {
  async function capture({ fetcher = fetch, now = () => new Date() } = {}) {
    validateCaptureTime(now().toISOString());
    const response = await fetcher(sourceUrl, {
      redirect: 'manual',
      headers: { accept: 'text/html', 'accept-encoding': 'identity' },
      signal: AbortSignal.timeout(15_000),
    });
    const contentType = response.headers.get('content-type')?.split(';')[0].trim().toLowerCase();
    if (response.redirected || (response.url && response.url !== sourceUrl) ||
        response.status !== 200 || contentType !== 'text/html') {
      await response.body?.cancel().catch(() => {});
      throw new Error(`Unexpected ${label} archive response (HTTP ${response.status}).`);
    }
    const bytes = await readBounded(response.body, archiveLimit);
    const manifest = await createManifest(bytes, now().toISOString());
    return { bytes, manifest };
  }

  async function saveCapture(directory, options) {
    if (typeof directory !== 'string' || directory.length === 0) throw new Error('Specify a new capture directory.');
    await mkdir(directory, { mode: 0o700 });
    const archivePath = join(directory, 'source.html');
    const manifestPath = join(directory, 'manifest.json');
    const fileOptions = { flag: 'wx', mode: 0o444 };
    try {
      const { bytes, manifest } = await capture(options);
      await writeFile(archivePath, bytes, fileOptions);
      await writeFile(manifestPath, `${JSON.stringify(manifest, null, 2)}\n`, fileOptions);
      return manifest;
    } catch (error) {
      await Promise.allSettled([unlink(archivePath), unlink(manifestPath)]);
      await rmdir(directory).catch(() => {});
      throw error;
    }
  }

  async function replaySaved(directory) {
    const [rawBytes, manifestBytes] = await Promise.all([
      readEvidenceFile(join(directory, 'source.html'), archiveLimit),
      readEvidenceFile(join(directory, 'manifest.json'), 8 * 1024),
    ]);
    const manifest = JSON.parse(new TextDecoder('utf-8', { fatal: true }).decode(manifestBytes));
    return replay(rawBytes, manifest);
  }

  return { capture, saveCapture, replaySaved };
}

export async function runPickCaptureCli(args, { saveCapture, replaySaved }, filename) {
  try {
    if (args.length === 2 && args[0] === '--replay') {
      console.log(JSON.stringify(await replaySaved(args[1]), null, 2));
      return;
    }
    if (args.length === 1 && !args[0].startsWith('-')) {
      console.log(JSON.stringify(await saveCapture(args[0]), null, 2));
      return;
    }
    throw new Error(`Usage: node --use-env-proxy ${filename} NEW_DIR\nReplay: node ${filename} --replay CAPTURE_DIR`);
  } catch (error) {
    console.error(error.message);
    process.exitCode = 1;
  }
}
