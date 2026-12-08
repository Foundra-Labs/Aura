import assert from 'node:assert/strict';
import { createHash } from 'node:crypto';
import { readFileSync } from 'node:fs';
import { test } from 'node:test';
import { gunzipSync } from 'node:zlib';
import { blsCpiExample, replayBlsCpiExample } from './official-bls-cpi.mjs';

const fixture = readFileSync(new URL('./bls-cpi-2024-12.html.gz', import.meta.url));
const archive = gunzipSync(fixture);

test('replay recovers the published December 2024 headline from the whole pinned BLS archive', async () => {
  const sha256 = createHash('sha256').update(archive).digest('hex');
  assert.equal(sha256, blsCpiExample.sha256);
  assert.equal(createHash('sha256').update(fixture).digest('hex'), blsCpiExample.downloadSha256);
  assert.notEqual(blsCpiExample.downloadSha256, sha256);
  const expected = { sourceId: 'bls-cpi', recordId: '2024-12', observedValue: 29, displayValue: '2.9%', sha256 };
  assert.deepEqual(await replayBlsCpiExample(fixture), expected);
  assert.deepEqual(await replayBlsCpiExample(new Uint8Array(archive).buffer), expected);
});

test('rejects altered compressed bytes and unverified releases', async () => {
  const tampered = Uint8Array.from(fixture);
  tampered[tampered.length - 17] ^= 1;
  await assert.rejects(replayBlsCpiExample(tampered), /SHA-256 mismatch/);

  const html = archive.toString('utf8');
  for (const [original, replacement] of [
    ['2024 M12 Results', '2024 M11 Results'],
    ['id="cpipress1.h.2.6"', 'id="cpipress1.h.2.7"'],
    ['cpipress1.h.2.6"><span class="datavalue">2.9', 'cpipress1.h.2.6"><span class="datavalue">9.2'],
  ]) {
    const edited = html.replace(original, replacement);
    assert.notEqual(edited, html);
    await assert.rejects(replayBlsCpiExample(Buffer.from(edited)), /BLS archive SHA-256 mismatch/);
  }

  const row = /<tr>\s*<th headers="cpipress1\.h\.1\.1" id="cpipress1\.r\.1">[\s\S]*?<\/tr>/.exec(html)[0];
  await assert.rejects(replayBlsCpiExample(Buffer.from(html.replace(row, row + row))), /Unexpected BLS archive bytes/);
});
