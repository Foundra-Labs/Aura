import { createHash } from 'node:crypto';
import { mkdir, rmdir, unlink, writeFile } from 'node:fs/promises';
import { join } from 'node:path';
import { pathToFileURL } from 'node:url';

const timeoutMs = 15_000;
const dateName = new Intl.DateTimeFormat('en-US', {
  timeZone: 'UTC', weekday: 'long', month: 'long', day: 'numeric', year: 'numeric',
});

function requireIsoDate(value, label) {
  const date = new Date(`${value}T00:00:00Z`);
  if (!/^\d{4}-\d{2}-\d{2}$/.test(value) || !Number.isFinite(date.getTime()) ||
      date.toISOString().slice(0, 10) !== value) {
    throw new Error(`${label} must be a calendar date in YYYY-MM-DD form.`);
  }
  return date;
}

function blsEdition(html, recordId, releaseDate, releaseId) {
  const [year, month] = recordId.split('-');
  const titles = Array.from(html.matchAll(/<title>\s*([^<]+?)\s*<\/title>/gi));
  if (titles.length !== 1 || titles[0][1] !== `Consumer Price Index News Release - ${year} M${month} Results`) {
    throw new Error('The BLS archive does not identify the requested CPI reference month.');
  }
  const headers = Array.from(html.matchAll(/<pre\b[^>]*>\s*Transmission of material in this release is embargoed until\s+(\d{1,2}:\d{2} [ap]\.m\. \(ET\))\s+([A-Za-z]+, [A-Za-z]+ \d{1,2}, \d{4})\s+(USDL-\d{2}-\d{4})\b/gi));
  if (headers.length !== 1 || headers[0][2] !== dateName.format(releaseDate) || headers[0][3] !== releaseId) {
    throw new Error('The BLS release date or USDL identifier does not match the requested edition.');
  }
  return { publisherEmbargoEt: headers[0][1], vintage: 'archive-as-observed', revisionIndicator: null };
}

function nyFedEdition(json, recordId) {
  const { refRates } = JSON.parse(json) ?? {};
  if (!Array.isArray(refRates) || refRates.length !== 1) {
    throw new Error('Expected exactly one NY Fed SOFR record.');
  }
  const [record] = refRates;
  if (record?.effectiveDate !== recordId || record.type !== 'SOFR') {
    throw new Error('The NY Fed SOFR effective date or rate type does not match.');
  }
  if (typeof record.percentRate !== 'number' || !/^-?\d+(?:\.\d{1,2})?$/.test(String(record.percentRate))) {
    throw new Error('The NY Fed SOFR percentRate must be stated in whole basis points.');
  }
  if (record.revisionIndicator !== '' && record.revisionIndicator !== 'Y') {
    throw new Error('The NY Fed SOFR revision indicator is unrecognized.');
  }
  return { vintage: 'api-as-observed', revisionIndicator: record.revisionIndicator };
}

function sourceEdition({ sourceId, recordId, releaseDate, releaseId }) {
  switch (sourceId) {
    case 'bls-cpi': {
      requireIsoDate(`${recordId}-01`, 'BLS reference month');
      const date = requireIsoDate(releaseDate, 'BLS release date');
      if (!/^USDL-\d{2}-\d{4}$/.test(releaseId)) throw new Error('Expected a BLS USDL-YY-NNNN release ID.');
      const [year, month, day] = releaseDate.split('-');
      return {
        url: `https://www.bls.gov/news.release/archives/cpi_${month}${day}${year}.htm`,
        contentType: 'text/html',
        filename: 'source.html',
        maxBytes: 4 * 1024 * 1024,
        identity: { sourceId, recordId, releaseDate, releaseId },
        parse: value => blsEdition(value, recordId, date, releaseId),
      };
    }
    case 'nyfed-sofr': {
      requireIsoDate(recordId, 'NY Fed SOFR effective date');
      const query = new URLSearchParams({ startDate: recordId, endDate: recordId, type: 'rate' });
      return {
        url: `https://markets.newyorkfed.org/api/rates/secured/sofr/search.json?${query}`,
        contentType: 'application/json',
        filename: 'source.json',
        maxBytes: 16 * 1024,
        identity: { sourceId, recordId },
        parse: value => nyFedEdition(value, recordId),
      };
    }
    default:
      throw new Error('Choose bls-cpi or nyfed-sofr.');
  }
}

async function readBounded(body, maxBytes) {
  if (!body) throw new Error('The official source returned no response body.');
  const reader = body.getReader();
  const chunks = [];
  let length = 0;
  try {
    while (true) {
      const { value, done } = await reader.read();
      if (done) break;
      length += value.byteLength;
      if (length > maxBytes) {
        await reader.cancel().catch(() => {});
        throw new Error('The official source response exceeded its byte limit.');
      }
      chunks.push(value);
    }
  } finally {
    reader.releaseLock();
  }
  if (length === 0) throw new Error('The official source returned an empty response body.');
  return Buffer.concat(chunks, length);
}

export async function captureOfficialSource(edition, { fetcher = fetch, now = () => new Date() } = {}) {
  const source = sourceEdition(edition);
  const response = await fetcher(source.url, {
    redirect: 'manual',
    headers: { accept: source.contentType, 'accept-encoding': 'identity' },
    signal: AbortSignal.timeout(timeoutMs),
  });
  const contentType = response.headers.get('content-type')?.split(';')[0].trim().toLowerCase();
  if (response.redirected || (response.url && response.url !== source.url) || response.status !== 200 ||
      contentType !== source.contentType) {
    await response.body?.cancel().catch(() => {});
    throw new Error(`Unexpected official source response (HTTP ${response.status}).`);
  }
  const bytes = await readBounded(response.body, source.maxBytes);
  const observedAt = now().toISOString();
  const publisher = source.parse(new TextDecoder('utf-8', { fatal: true }).decode(bytes));
  const manifest = {
    schemaVersion: 1,
    ...source.identity,
    sourceUrl: source.url,
    publisher,
    observation: {
      observedAt,
      contentType,
      byteLength: bytes.byteLength,
      sha256: createHash('sha256').update(bytes).digest('hex'),
      file: source.filename,
    },
  };
  return { bytes, manifest };
}

export async function saveOfficialSourceCapture(edition, directory, options) {
  const { bytes, manifest } = await captureOfficialSource(edition, options);
  const bodyPath = join(directory, manifest.observation.file);
  const manifestPath = join(directory, 'manifest.json');
  const fileOptions = { flag: 'wx', mode: 0o444 };
  await mkdir(directory, { mode: 0o700 });
  try {
    await writeFile(bodyPath, bytes, fileOptions);
    await writeFile(manifestPath, `${JSON.stringify(manifest, null, 2)}\n`, fileOptions);
  } catch (error) {
    await Promise.allSettled([unlink(bodyPath), unlink(manifestPath)]);
    await rmdir(directory).catch(() => {});
    throw error;
  }
  return manifest;
}

async function main([sourceId, recordId, ...args]) {
  let edition;
  let directory;
  if (sourceId === 'bls-cpi' && args.length === 3) {
    const [releaseDate, releaseId, output] = args;
    edition = { sourceId, recordId, releaseDate, releaseId };
    directory = output;
  } else if (sourceId === 'nyfed-sofr' && args.length === 1) {
    [directory] = args;
    edition = { sourceId, recordId };
  } else {
    throw new Error('Usage:\n  node pilot/capture-official-source.mjs bls-cpi YYYY-MM YYYY-MM-DD USDL-YY-NNNN NEW_DIR\n  node pilot/capture-official-source.mjs nyfed-sofr YYYY-MM-DD NEW_DIR');
  }
  const manifest = await saveOfficialSourceCapture(edition, directory);
  console.log(`Captured ${manifest.sourceId} ${manifest.recordId} (${manifest.observation.sha256}) in ${directory}`);
}

if (process.argv[1] && pathToFileURL(process.argv[1]).href === import.meta.url) {
  await main(process.argv.slice(2)).catch(error => {
    console.error(error.message);
    process.exitCode = 1;
  });
}
