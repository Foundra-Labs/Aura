const archiveBytes = 1_369_822;
const gzipBytes = 98_619;
const gzipSha256 = 'db38d1e2eeb69d4e54bdb0297ca51ce4b73bcb3afc0f615b4a57436168af225a';

export const blsCpiExample = Object.freeze({
  id: 'bls-cpi-2024-12',
  sourceId: 'bls-cpi',
  recordId: '2024-12',
  title: 'U.S. CPI-U, December 2024',
  publisher: 'U.S. Bureau of Labor Statistics',
  releaseDate: '2025-01-15',
  releaseId: 'USDL-25-0021',
  unit: 'tenths-percent',
  metric: 'All items, U.S. city average, unadjusted 12-month percent change',
  sourceUrl: 'https://www.bls.gov/news.release/archives/cpi_01152025.htm',
  fixturePath: '/markets/sources/bls-cpi-2024-12.html.gz',
  sha256: '73601e35ed334ceb7820f2504f05df32c676683f6ba682bf6b0f8a8fbba7d75c',
  downloadSha256: gzipSha256,
  scope: 'Historical replay of a captured BLS archive. The capture alone cannot prove the first-publication vintage.',
});

async function sha256(bytes) {
  const digest = await crypto.subtle.digest('SHA-256', bytes);
  return Array.from(new Uint8Array(digest), byte => byte.toString(16).padStart(2, '0')).join('');
}

async function verifyArchive(input) {
  const bytes = input instanceof ArrayBuffer ? new Uint8Array(input) : input;
  if (!(bytes instanceof Uint8Array) || ![archiveBytes, gzipBytes].includes(bytes.byteLength)) {
    throw new Error('Unexpected BLS archive bytes.');
  }
  let archive = Uint8Array.from(bytes);
  if (archive.byteLength === gzipBytes) {
    // Only decompress the known transport artifact. The original archive is verified separately.
    if (await sha256(archive) !== gzipSha256) throw new Error('BLS compressed fixture SHA-256 mismatch.');
    const stream = new Blob([archive]).stream().pipeThrough(new DecompressionStream('gzip'));
    archive = new Uint8Array(await new Response(stream).arrayBuffer());
  }
  if (archive.byteLength !== archiveBytes || await sha256(archive) !== blsCpiExample.sha256) {
    throw new Error('BLS archive SHA-256 mismatch.');
  }
  return new TextDecoder('utf-8', { fatal: true }).decode(archive);
}

function one(matches, field) {
  const [first, second] = matches;
  if (!first || second) throw new Error(`Expected exactly one BLS ${field}.`);
  return first[1];
}

function headlineFromArchive(html) {
  // The selectors intentionally accept the archived Table 1 schema only.
  const title = one(html.matchAll(/<title>\s*([^<]+?)\s*<\/title>/g), 'release title');
  if (title !== 'Consumer Price Index News Release - 2024 M12 Results') throw new Error('Unexpected BLS release month.');

  const table = one(html.matchAll(/<table\b[^>]*\bid="cpipress1"[^>]*>([\s\S]*?)<\/table>/g), 'Table 1');
  const caption = one(table.matchAll(/<caption>\s*<span class="tableTitle">([^<]+)<\/span>/g), 'Table 1 title');
  if (caption !== 'Table 1. Consumer Price Index for All Urban Consumers (CPI-U): U.S. city average, by expenditure category, December 2024') {
    throw new Error('Unexpected BLS index or reference period.');
  }
  const group = one(table.matchAll(/<th\b[^>]*\bid="cpipress1\.h\.1\.6"[^>]*>([^<]*)<\/th>/g), 'unadjusted heading');
  const period = one(table.matchAll(/<th\b[^>]*\bheaders="cpipress1\.h\.1\.6"[^>]*\bid="cpipress1\.h\.2\.6"[^>]*>([\s\S]*?)<\/th>/g), '12-month heading');
  if (group !== 'Unadjusted percent change' || period.replace(/<br\s*\/?>/g, '') !== 'Dec.2023-Dec.2024') {
    throw new Error('Unexpected BLS percent-change column.');
  }
  const rows = Array.from(table.matchAll(/<tr\b[^>]*>([\s\S]*?)<\/tr>/g));
  const headline = one(rows.filter(([, row]) => /<th\b[^>]*>\s*<p\b[^>]*>All items<\/p>\s*<\/th>/.test(row)), 'All items row');
  if (!/<th\b[^>]*\bid="cpipress1\.r\.1"[^>]*>\s*<p\b[^>]*>All items<\/p>\s*<\/th>/.test(headline)) {
    throw new Error('Unexpected BLS All items row.');
  }
  const value = one(headline.matchAll(/<td headers="cpipress1\.r\.1 cpipress1\.h\.1\.6 cpipress1\.h\.2\.6">\s*<span class="datavalue">([^<]+)<\/span>\s*<\/td>/g), 'annual CPI-U value');
  if (!/^-?(?:0|[1-9]\d{0,2})\.\d$/.test(value)) throw new Error('Unexpected BLS headline precision.');
  return value;
}

export async function replayBlsCpiExample(bytes) {
  const value = headlineFromArchive(await verifyArchive(bytes));
  return {
    sourceId: blsCpiExample.sourceId,
    recordId: blsCpiExample.recordId,
    observedValue: Number(value.replace('.', '')),
    displayValue: `${value}%`,
    sha256: blsCpiExample.sha256,
  };
}
