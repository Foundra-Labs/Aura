export const sourceUrl = 'https://earthquake.usgs.gov/fdsnws/event/1/query?format=csv&eventid=ci38457511';
export const archiveSha256 = 'b744f2196571408e4d754fbc80eb032637541880b86006bf9ff90ddc694b329b';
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

export async function verifiedLeanInput(input) {
  if (input.byteLength !== 353) throw new Error('USGS archive byte pin does not match.');
  const bytes = new Uint8Array(input);
  const digest = await crypto.subtle.digest('SHA-256', bytes);
  const sha256 = Array.from(new Uint8Array(digest), byte => byte.toString(16).padStart(2, '0')).join('');
  if (sha256 !== archiveSha256) throw new Error('USGS archive byte pin does not match.');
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

export const earthquakeOracleExample = {
  id: 'ridgecrest-earthquake-magnitude',
  category: 'Earth science',
  title: 'Did the Ridgecrest earthquake reach magnitude 7.1?',
  sourceLabel: 'USGS Earthquake Catalog',
  sourceUrl,
  capturePath: '/markets/replay/usgs-ridgecrest-2019.csv',
  sha256: archiveSha256,
  observation: 'July 6, 2019 UTC · reviewed catalog edition updated December 3, 2026',
  rule: 'Yes if the reviewed catalog row for ci38457511 reports Mw 7.10 or higher. No below 7.10. An altered or unavailable capture stays unverified.',
  async replay(bytes) {
    const { observation, thresholdHundredths } = await verifiedLeanInput(bytes);
    const magnitude = observation.magnitudeHundredths;
    return {
      sha256: archiveSha256,
      displayValue: `Mw ${(magnitude / 100).toFixed(2)}`,
      verdict: magnitude >= thresholdHundredths ? 'yes' : 'no',
    };
  },
};
