const marketPath = '/markets/';
const loopbackHosts = new Set(['localhost', '127.0.0.1', '[::1]']);
const eventIdPattern = /^[a-z0-9][a-z0-9-]{0,127}$/u;
const requestIdPattern = /^[0-9a-f]{8}-[0-9a-f]{4}-4[0-9a-f]{3}-[89ab][0-9a-f]{3}-[0-9a-f]{12}$/u;
const addressPattern = /^[1-9A-HJ-NP-Za-km-z]{32,44}$/u;

function matches(value, pattern) {
  return typeof value === 'string' && pattern.exec(value)?.[0] === value;
}

function canonicalOrigin(origin) {
  if (typeof origin !== 'string') return null;
  try {
    const url = new URL(origin);
    if (url.protocol !== 'https:' && !(url.protocol === 'http:' && loopbackHosts.has(url.hostname))) return null;
    return origin === url.origin || origin === `${url.origin}/` ? url.origin : null;
  } catch {
    return null;
  }
}

function encodeLink(origin, { kind, eventId, requestId, address }) {
  const fragment = kind === 'request' ? `walletRequest=${requestId}` : `walletReply=${requestId}&address=${address}`;
  return `${origin}${marketPath}?event=${eventId}#${fragment}`;
}

function validateFields(origin, eventId, requestId) {
  const site = canonicalOrigin(origin);
  if (!site) throw new TypeError('Use an HTTPS origin or a loopback HTTP origin.');
  if (!matches(eventId, eventIdPattern)) throw new TypeError('Use a canonical event ID.');
  if (!matches(requestId, requestIdPattern)) throw new TypeError('Use a lowercase UUIDv4 request ID.');
  return site;
}

export function makeWalletRequestLink(origin, { eventId, requestId }) {
  return encodeLink(validateFields(origin, eventId, requestId), { kind: 'request', eventId, requestId });
}

export function makeWalletReplyLink(origin, { eventId, requestId, address }) {
  const site = validateFields(origin, eventId, requestId);
  if (!matches(address, addressPattern)) throw new TypeError('Use a base58 Solana wallet address.');
  return encodeLink(site, { kind: 'reply', eventId, requestId, address });
}

export function readWalletRequestLink(url, origin) {
  const site = canonicalOrigin(origin);
  const input = url instanceof URL ? url.href : url;
  if (!site || typeof input !== 'string') return null;

  try {
    const target = new URL(input);
    if (target.origin !== site || target.pathname !== marketPath) return null;

    const eventId = target.searchParams.get('event');
    const fragment = new URLSearchParams(target.hash.slice(1));
    const request = fragment.get('walletRequest');
    const requestId = request ?? fragment.get('walletReply');
    if (!matches(eventId, eventIdPattern) || !matches(requestId, requestIdPattern)) return null;

    const address = fragment.get('address');
    if (request === null && !matches(address, addressPattern)) return null;
    const link = request === null ? { kind: 'reply', eventId, requestId, address } : { kind: 'request', eventId, requestId };

    // Reject duplicate or extra fields as well as noncanonical encoding of otherwise valid values.
    return input === encodeLink(site, link) ? link : null;
  } catch {
    return null;
  }
}
