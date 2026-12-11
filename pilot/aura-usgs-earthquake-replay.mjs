import { readFile } from 'node:fs/promises';
import { resolve } from 'node:path';
import { pathToFileURL } from 'node:url';

import { verifiedLeanInput } from './aura-usgs-archive.mjs';

const archive = new URL('../fixtures/usgs-ridgecrest-2019/ci38457511.csv', import.meta.url);

if (process.argv[1] && import.meta.url === pathToFileURL(resolve(process.argv[1])).href) {
  try {
    const [capture, ...extra] = process.argv.slice(2);
    if (extra.length) throw new Error('Usage: node pilot/aura-usgs-earthquake-replay.mjs [capture.csv]');
    console.log(JSON.stringify(await verifiedLeanInput(await readFile(capture ?? archive))));
  } catch (error) {
    console.error(error.message);
    process.exitCode = 1;
  }
}
