const archiveBytes = 1_369_822;
const gzipBytes = 98_619;
const gzipSha256 = 'db38d1e2eeb69d4e54bdb0297ca51ce4b73bcb3afc0f615b4a57436168af225a';
const releaseDateFormat = new Intl.DateTimeFormat('en-US', {
  timeZone: 'UTC', weekday: 'long', month: 'long', day: 'numeric', year: 'numeric',
});
const monthFormat = new Intl.DateTimeFormat('en-US', { timeZone: 'UTC', month: 'long' });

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

export async function sha256Hex(bytes) {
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
    if (await sha256Hex(archive) !== gzipSha256) throw new Error('BLS compressed fixture SHA-256 mismatch.');
    const stream = new Blob([archive]).stream().pipeThrough(new DecompressionStream('gzip'));
    archive = new Uint8Array(await new Response(stream).arrayBuffer());
  }
  if (archive.byteLength !== archiveBytes || await sha256Hex(archive) !== blsCpiExample.sha256) {
    throw new Error('BLS archive SHA-256 mismatch.');
  }
  return new TextDecoder('utf-8', { fatal: true }).decode(archive);
}

function one(matches, field) {
  const [first, second] = matches;
  if (!first || second) throw new Error(`Expected exactly one BLS ${field}.`);
  return first;
}

export function readBlsCpiArchive(html, { recordId, releaseDate, releaseId } = {}) {
  // The selectors intentionally accept the archived Table 1 schema only.
  const periodMatch = /^(\d{4})-(0[1-9]|1[0-2])$/.exec(recordId);
  const release = new Date(`${releaseDate}T00:00:00Z`);
  if (!periodMatch || !Number.isFinite(release.getTime()) || release.toISOString().slice(0, 10) !== releaseDate) {
    throw new Error('Expected the CPI reference month and the exact BLS release date.');
  }
  const [, year, month] = periodMatch;
  const monthName = monthFormat.format(new Date(`${recordId}-01T00:00:00Z`));
  const [, title] = one(html.matchAll(/<title>\s*([^<]+?)\s*<\/title>/g), 'release title');
  if (title !== `Consumer Price Index News Release - ${year} M${month} Results`) {
    throw new Error('Unexpected BLS release month.');
  }
  const [, publisherEmbargoEt, date, publisherReleaseId] = one(html.matchAll(
    /<[pP][rR][eE]\b[^>]*>\s*Transmission of material in this release is embargoed until\s+((?:[1-9]|1[0-2]):[0-5]\d [ap]\.m\. \(ET\))\s+([A-Za-z]+, [A-Za-z]+ \d{1,2}, \d{4})\s+(USDL-\d{2}-\d{4})\b/g,
  ), 'publisher release header');
  if (date !== releaseDateFormat.format(release) ||
      publisherReleaseId.slice(5, 7) !== releaseDate.slice(2, 4) ||
      (releaseId !== undefined && publisherReleaseId !== releaseId)) {
    throw new Error('Unexpected BLS release date or identifier.');
  }

  const [, table] = one(html.matchAll(/<table\b[^>]*\sid="cpipress1"[^>]*>([\s\S]*?)<\/table>/g), 'Table 1');
  const [, caption] = one(table.matchAll(/<caption>\s*<span class="tableTitle">([^<]+)<\/span>/g), 'Table 1 title');
  if (caption !== `Table 1. Consumer Price Index for All Urban Consumers (CPI-U): U.S. city average, by expenditure category, ${monthName} ${year}`) {
    throw new Error('Unexpected BLS index or reference period.');
  }
  const [, group] = one(table.matchAll(/<th\b[^>]*\sid="cpipress1\.h\.1\.6"[^>]*>([^<]*)<\/th>/g), 'unadjusted heading');
  const [, period] = one(table.matchAll(/<th\b[^>]*\sheaders="cpipress1\.h\.1\.6"[^>]*\sid="cpipress1\.h\.2\.6"[^>]*>([\s\S]*?)<\/th>/g), '12-month heading');
  const shortMonth = monthName.slice(0, 3);
  const yearRange = `${shortMonth}${Number(year) - 1}-${shortMonth}${year}`;
  if (group.trim() !== 'Unadjusted percent change' || period.replace(/<br\s*\/?>|[.\s]/g, '') !== yearRange) {
    throw new Error('Unexpected BLS percent-change column.');
  }
  const rows = Array.from(table.matchAll(/<tr\b[^>]*>([\s\S]*?)<\/tr>/g));
  const [, headline] = one(rows.filter(([, row]) => /<th\b[^>]*>\s*<p\b[^>]*>All items<\/p>\s*<\/th>/.test(row)), 'All items row');
  if (!/<th\b[^>]*\sid="cpipress1\.r\.1"[^>]*>\s*<p\b[^>]*>All items<\/p>\s*<\/th>/.test(headline)) {
    throw new Error('Unexpected BLS All items row.');
  }
  const [, cell] = one(headline.matchAll(/<td headers="cpipress1\.r\.1 cpipress1\.h\.1\.6 cpipress1\.h\.2\.6">([\s\S]*?)<\/td>/g), 'annual CPI-U cell');
  const trimmed = cell.trim();
  const numericSpan = /^<span class="datavalue">([^<]*)<\/span>$/.exec(trimmed);
  const value = (numericSpan?.[1] ?? trimmed).trim();
  if (/^(?:-|—|&mdash;|&nbsp;)?$/.test(value)) {
    return { releaseId: publisherReleaseId, publisherEmbargoEt, observedValue: null, displayValue: null };
  }
  if (!numericSpan || !/^-?(?:0|[1-9]\d{0,2})\.\d$/.test(value)) throw new Error('Unexpected BLS headline precision.');
  return {
    releaseId: publisherReleaseId,
    publisherEmbargoEt,
    observedValue: Number(value.replace('.', '')),
    displayValue: `${value}%`,
  };
}

export async function replayBlsCpiExample(bytes) {
  const { observedValue, displayValue } = readBlsCpiArchive(await verifyArchive(bytes), blsCpiExample);
  if (observedValue === null) throw new Error('The historical BLS headline is unavailable.');
  return {
    sourceId: blsCpiExample.sourceId,
    recordId: blsCpiExample.recordId,
    observedValue,
    displayValue,
    sha256: blsCpiExample.sha256,
  };
}
