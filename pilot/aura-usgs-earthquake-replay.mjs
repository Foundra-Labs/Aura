import { createHash } from 'node:crypto';
import { readFile } from 'node:fs/promises';
import { resolve } from 'node:path';
import { pathToFileURL } from 'node:url';

export const sourceUrl = 'https://earthquake.usgs.gov/fdsnws/event/1/query?format=csv&eventid=ci38457511';
export const archiveSha256 = 'b744f2196571408e4d754fbc80eb032637541880b86006bf9ff90ddc694b329b';
const archive = new URL('../fixtures/usgs-ridgecrest-2019/ci38457511.csv', import.meta.url);
const headers = [
  'time', 'latitude', 'longitude', 'depth', 'mag', 'magType', 'nst', 'gap', 'dmin', 'rms', 'net',
  'id', 'updated', 'place', 'type', 'horizontalError', 'depthError', 'magError', 'magNst', 'status',
  'locationSource', 'magSource',
];

function magnitudeHundredths(value) {
  const match = /^(\d{1,2})(?:\.(\d{1,2}))?$/.exec(value);
  if (!match) throw new Error('Invalid USGS magnitude precision.');
  return Number(match[1]) * 100 + Number((match[2] ?? '').padEnd(2, '0'));
}

function captureFields(bytes) {
  const [header, row, trailing, ...extra] = new TextDecoder('utf-8', { fatal: true })
    .decode(bytes).split(/\r?\n/);
  if (header !== headers.join(',') || !row || trailing !== '' || extra.length) {
    throw new Error('Expected one USGS catalog row.');
  }
  const fields = [];
  let end = 0;
  for (const match of row.matchAll(/(?:^|,)(?:"((?:[^"]|"")*)"|([^",]*))(?=,|$)/g)) {
    if (match.index !== end) throw new Error('Invalid USGS CSV field.');
    fields.push(match[1]?.replaceAll('""', '"') ?? match[2]);
    end += match[0].length;
  }
  if (end !== row.length || fields.length !== headers.length) {
    throw new Error('Invalid USGS catalog column count.');
  }
  return Object.fromEntries(headers.map((name, index) => [name, fields[index]]));
}

export function verifiedLeanInput(bytes) {
  if (bytes.length !== 353 || createHash('sha256').update(bytes).digest('hex') !== archiveSha256) {
    throw new Error('USGS archive byte pin does not match.');
  }
  const row = captureFields(bytes);
  return {
    observation: {
      source: sourceUrl,
      eventId: row.id,
      originUtc: row.time,
      updatedUtc: row.updated,
      network: row.net,
      magnitudeSource: row.magSource,
      eventType: row.type,
      magnitudeType: row.magType,
      reviewStatus: row.status,
      magnitudeHundredths: magnitudeHundredths(row.mag),
    },
    thresholdHundredths: 710,
  };
}

if (process.argv[1] && import.meta.url === pathToFileURL(resolve(process.argv[1])).href) {
  try {
    const [capture, ...extra] = process.argv.slice(2);
    if (extra.length) throw new Error('Usage: node pilot/aura-usgs-earthquake-replay.mjs [capture.csv]');
    console.log(JSON.stringify(verifiedLeanInput(await readFile(capture ?? archive))));
  } catch (error) {
    console.error(error.message);
    process.exitCode = 1;
  }
}
