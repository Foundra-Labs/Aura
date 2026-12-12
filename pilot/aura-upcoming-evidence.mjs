export const upcomingEvidenceLimit = 2 * 1024 * 1024;
export const upcomingArchiveLimit = 4 * Math.ceil(upcomingEvidenceLimit / 3) + 32_768;
export const upcomingArchiveFormat = 'foundra-aura/upcoming-evidence/v1';
export const upcomingTermsFormat = 'foundra-aura/upcoming-terms/v1';
const archiveFields = ['format', 'terms', 'termsSha256', 'capturedAt', 'evidenceSha256',
  'captureBase64', 'verdict', 'displayValue'];
const decoder = new TextDecoder('utf-8', { fatal: true, ignoreBOM: true });

export function readUpcomingArchive(bytes) {
  if (!(bytes instanceof Uint8Array) || !bytes.byteLength || bytes.byteLength > upcomingArchiveLimit) {
    throw new Error('Invalid evidence archive size.');
  }
  const text = decoder.decode(bytes);
  const archive = JSON.parse(text);
  if (!archive || typeof archive !== 'object' || Array.isArray(archive)) throw new Error('Invalid evidence archive encoding.');
  const fields = Object.keys(archive);
  if (fields.length !== archiveFields.length || !archiveFields.every((field, index) => fields[index] === field)) {
    throw new Error('Invalid evidence archive encoding.');
  }
  const canonical = text.endsWith('\n') ? `${JSON.stringify(archive, null, 2)}\n` : JSON.stringify(archive);
  if (text !== canonical) throw new Error('Invalid evidence archive encoding.');
  return archive;
}

export function upcomingTerms(event) {
  const { id, category, question, sourceLabel, sourceUrl, closesAt, resolvesAfter, captureThrough, rule, ruleData } = event;
  return { format: upcomingTermsFormat, id, category, question, sourceLabel, sourceUrl,
    closesAt, resolvesAfter, captureThrough, rule, ruleData };
}

async function sha256(bytes) {
  const hash = await crypto.subtle.digest('SHA-256', bytes);
  return Array.from(new Uint8Array(hash), byte => byte.toString(16).padStart(2, '0')).join('');
}

export function upcomingTermsSha256(event) {
  return sha256(new TextEncoder().encode(JSON.stringify(upcomingTerms(event))));
}

export async function readUpcomingBytes(response, limit = upcomingEvidenceLimit) {
  const body = response.body;
  if (!body) throw new Error('Evidence has no body.');
  if (Number(response.headers.get('content-length')) > limit) {
    await body.cancel().catch(() => {});
    throw new Error('Evidence exceeds the capture byte limit.');
  }
  const reader = body.getReader();
  const chunks = [];
  let length = 0;
  try {
    for (;;) {
      const { done, value } = await reader.read();
      if (done) break;
      length += value.byteLength;
      if (length > limit) {
        await reader.cancel().catch(() => {});
        throw new Error('Evidence exceeds the capture byte limit.');
      }
      chunks.push(value);
    }
  } finally {
    reader.releaseLock();
  }
  const bytes = new Uint8Array(length);
  let offset = 0;
  for (const chunk of chunks) {
    bytes.set(chunk, offset);
    offset += chunk.byteLength;
  }
  return bytes;
}

function checkCaptureTime(event, capturedAt) {
  const stamp = Date.parse(capturedAt);
  const start = Date.parse(event.resolvesAfter);
  const end = Date.parse(event.captureThrough);
  if (typeof capturedAt !== 'string' || !Number.isFinite(stamp) ||
      new Date(stamp).toISOString() !== capturedAt ||
      !(stamp >= start && stamp <= end)) {
    throw new Error('The capture timestamp falls outside the locked collection window.');
  }
  return stamp;
}

function encodeCapture(bytes) {
  let binary = '';
  for (let start = 0; start < bytes.length; start += 16_384) {
    binary += String.fromCharCode(...bytes.subarray(start, start + 16_384));
  }
  return btoa(binary);
}

async function checkedVerdict(event, bytes, capturedAt) {
  const result = await event.replay(bytes, { capturedAt });
  if (result === null) return null;
  if (!['yes', 'no'].includes(result?.verdict) || typeof result.displayValue !== 'string' || !result.displayValue) {
    throw new Error('The source did not produce a usable verdict.');
  }
  return { verdict: result.verdict, displayValue: result.displayValue };
}

export async function createUpcomingEvidence(event, input, capturedAt) {
  const captureTime = checkCaptureTime(event, capturedAt);
  if (!(input instanceof Uint8Array) || input.byteLength === 0 || input.byteLength > upcomingEvidenceLimit) {
    throw new Error('Capture must contain bounded original bytes.');
  }
  const bytes = new Uint8Array(input);
  const result = await checkedVerdict(event, bytes, captureTime);
  if (!result) return null;
  return {
    format: upcomingArchiveFormat,
    terms: upcomingTerms(event),
    termsSha256: await upcomingTermsSha256(event),
    capturedAt,
    evidenceSha256: await sha256(bytes),
    captureBase64: encodeCapture(bytes),
    ...result,
  };
}

export async function replayUpcomingEvidence(event, archive) {
  if (archive?.format !== upcomingArchiveFormat || archive.termsSha256 !== await upcomingTermsSha256(event) ||
      JSON.stringify(archive.terms) !== JSON.stringify(upcomingTerms(event))) {
    throw new Error('Evidence does not match the locked event terms.');
  }
  const captureTime = checkCaptureTime(event, archive.capturedAt);
  const encoded = archive.captureBase64;
  const maxEncoded = 4 * Math.ceil(upcomingEvidenceLimit / 3);
  if (typeof encoded !== 'string' || !encoded || encoded.length > maxEncoded) {
    throw new Error('Invalid evidence capture.');
  }
  const binary = atob(encoded);
  if (!binary.length || binary.length > upcomingEvidenceLimit || btoa(binary) !== encoded) {
    throw new Error('Invalid evidence capture.');
  }
  const bytes = new Uint8Array(binary.length);
  for (let index = 0; index < binary.length; index++) bytes[index] = binary.charCodeAt(index);
  if (archive.evidenceSha256 !== await sha256(bytes)) {
    throw new Error('The capture bytes do not match their SHA-256.');
  }
  const result = await checkedVerdict(event, bytes, captureTime);
  if (!result || result.verdict !== archive.verdict || result.displayValue !== archive.displayValue) {
    throw new Error('The archived verdict does not match an independent replay.');
  }
  return { ...result, capturedAt: archive.capturedAt, evidenceSha256: archive.evidenceSha256 };
}
