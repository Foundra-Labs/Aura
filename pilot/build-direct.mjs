import { copyFile, mkdir, readFile, rm, writeFile } from 'node:fs/promises';
import { dirname } from 'node:path';
import { fileURLToPath } from 'node:url';
import { directAssetHeaders, directAssets, directHeaders, directPagePolicy } from './direct-assets.mjs';
import { buildNoaaReceiptAssets } from './build-noaa-receipt-assets.mjs';

const output = new URL('../build/direct-site/', import.meta.url);
const retiredAssets = [
  'markets/feeds.js', 'sports/index.html', 'sports/app.js', 'sports/style.css',
  'markets/official-nyfed-sofr.mjs', 'markets/sources/nyfed-sofr-2025-01-02.json',
];
await Promise.all(retiredAssets.map(asset => rm(new URL(asset, output), { force: true })));
for (const [name, source, mime] of directAssets) {
  const file = new URL(name, output);
  const input = new URL(source, import.meta.url);
  await mkdir(dirname(fileURLToPath(file)), { recursive: true });
  if (mime === 'text/html') {
    const html = await readFile(input, 'utf8');
    await writeFile(file, html.replace('<meta charset="utf-8">', '<meta charset="utf-8">\n' +
      '  <meta http-equiv="Content-Security-Policy" content="' + directPagePolicy + '">\n' +
      '  <meta name="referrer" content="' + directHeaders['Referrer-Policy'] + '">'));
  } else {
    await copyFile(input, file);
  }
}
for (const [path, , bytes] of await buildNoaaReceiptAssets()) {
  const file = new URL(path.slice(1), output);
  await mkdir(dirname(fileURLToPath(file)), { recursive: true });
  await writeFile(file, bytes);
}
await copyFile(new URL('markets/index.html', output), new URL('index.html', output));
const headerBlocks = [['/*', directHeaders], ...Object.entries(directAssetHeaders)];
await writeFile(new URL('_headers', output), headerBlocks.map(([path, headers]) => {
  const fields = Object.entries(headers).map(([name, value]) => `  ${name}: ${value}`);
  return [path, ...fields].join('\n');
}).join('\n\n') + '\n');
await writeFile(new URL('_redirects', output), '/ /markets/ 302\n');
console.log(fileURLToPath(output));
