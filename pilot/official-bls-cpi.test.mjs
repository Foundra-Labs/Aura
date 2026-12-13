import assert from 'node:assert/strict';
import { createHash } from 'node:crypto';
import { readFileSync } from 'node:fs';
import { test } from 'node:test';
import { gunzipSync } from 'node:zlib';
import { blsCpiExample, readBlsCpiArchive, replayBlsCpiExample } from './official-bls-cpi.mjs';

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

function readHeadlineWithCell(markup) {
  const html = archive.toString('utf8');
  const header = '<td headers="cpipress1.r.1 cpipress1.h.1.6 cpipress1.h.2.6">';
  const original = header + '<span class="datavalue">2.9</span></td>';
  assert.ok(html.includes(original), 'Expected the pinned annual All items cell');
  return readBlsCpiArchive(html.replace(original, () => header + markup + '</td>'), blsCpiExample);
}

// Each row gives the expected tenths of a percent for the three cell layouts.
// A missing observation (null) is different from a malformed headline.
const invalid = 'invalid';
const headlineCases = [
  // Text,     datavalue span, bare cell, italic cell
  ['2.9',      29,            invalid,   invalid],
  ['-2.6',    -26,            invalid,   invalid],
  ['0.0',       0,            invalid,   invalid],
  ['-0.4',     -4,            invalid,   invalid],
  ['-0.0',      0,            invalid,   invalid],
  ['3.10',    invalid,        invalid,   invalid],
  ['2.00',    invalid,        invalid,   invalid],
  ['+1.0',    invalid,        invalid,   invalid],
  ['02.9',    invalid,        invalid,   invalid],
  ['&nbsp;',  null,           null,      invalid],
  ['—',       null,           null,      invalid],
  ['8',       invalid,        invalid,   invalid],
  ['100.0',   1000,           invalid,   invalid],
  ['0.5',     5,              invalid,   invalid],
  ['  ',      null,           null,      invalid],
];

for (const [text, span, bare, italic] of headlineCases) {
  test('reads the CPI headline ' + JSON.stringify(text) + ' in each cell layout', () => {
    for (const [markup, expected] of [
      ['<span class="datavalue">' + text + '</span>', span],
      [text, bare],
      ['<em>' + text + '</em>', italic],
    ]) {
      if (expected === invalid) {
        assert.throws(() => readHeadlineWithCell(markup), /headline precision/, markup);
      } else {
        const headline = readHeadlineWithCell(markup);
        assert.ok(headline.observedValue === expected, markup + ' should yield ' + expected);
        assert.equal(headline.displayValue, expected === null ? null : text + '%', markup);
      }
    }
  });
}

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
