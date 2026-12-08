const effectiveDate = '2025-01-02';
const captureSha256 = 'e22ac63546e71e912920e9a62be9a204338281bbb30dbf13a1bd7c0ac9fb4713';

export const nyFedSofrExample = Object.freeze({
  id: 'nyfed-sofr-2025-01-02',
  sourceId: 'nyfed-sofr',
  recordId: effectiveDate,
  title: 'SOFR effective January 2, 2025',
  publisher: 'Federal Reserve Bank of New York',
  sourceUrl: 'https://markets.newyorkfed.org/api/rates/secured/sofr/search.json?startDate=01/02/2025&endDate=01/02/2025&type=rate',
  fixturePath: '/markets/sources/nyfed-sofr-2025-01-02.json',
});

function percentToBasisPoints(value) {
  const parts = typeof value === 'number' && /^(\d+)(?:\.(\d{1,2}))?$/.exec(String(value));
  if (!parts) throw new Error('Expected a SOFR percent rate in whole basis points.');
  const basisPoints = Number(parts[1]) * 100 + Number((parts[2] ?? '').padEnd(2, '0'));
  if (!Number.isSafeInteger(basisPoints)) throw new Error('The SOFR rate exceeds the supported precision.');
  return basisPoints;
}

// Replay a pinned historical HTTPS capture. The source's response supplies no
// publication signature or first-publication receipt.
export async function replayNyFedSofrExample(bytes) {
  if (!(bytes instanceof Uint8Array || bytes instanceof ArrayBuffer) || bytes.byteLength < 1 || bytes.byteLength > 4096) {
    throw new Error('Provide the captured NY Fed SOFR response bytes.');
  }
  const capture = bytes instanceof Uint8Array ? new Uint8Array(bytes) : new Uint8Array(bytes.slice(0));
  const document = JSON.parse(new TextDecoder('utf-8', { fatal: true }).decode(capture));
  if (!Array.isArray(document?.refRates) || document.refRates.length !== 1) {
    throw new Error('Expected exactly one NY Fed SOFR record.');
  }
  const [record] = document.refRates;
  if (record?.effectiveDate !== effectiveDate || record.type !== 'SOFR' || record.revisionIndicator !== '') {
    throw new Error('The NY Fed SOFR record date, rate type, or revision differs from the captured example.');
  }
  const observedValue = percentToBasisPoints(record.percentRate);
  const digest = new Uint8Array(await crypto.subtle.digest('SHA-256', capture));
  const sha256 = Array.from(digest, byte => byte.toString(16).padStart(2, '0')).join('');
  if (sha256 !== captureSha256) throw new Error('The NY Fed SOFR response does not match the pinned capture.');
  return {
    sourceId: nyFedSofrExample.sourceId,
    recordId: effectiveDate,
    observedValue,
    displayValue: `${Math.floor(observedValue / 100)}.${String(observedValue % 100).padStart(2, '0')}%`,
    sha256,
  };
}
