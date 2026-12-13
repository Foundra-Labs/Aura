import { getBoardWagerEvent } from './aura-board-wager.mjs';
import { PROOF_MARKET_PROGRAM } from './aura-market-deployment.js';

export const devnetReporterRosterPath = '/api/aura-devnet-reporters';
export const devnetReporterRosterFormat = 'foundra-aura/devnet-reporter-roster/v1';
const network = 'solana:devnet';
const maxConfigBytes = 8_192;
const maxEvents = 64;
const fields = ['format', 'network', 'program', 'label', 'reporters', 'eventIds', 'expiresAt'];
const eventPattern = /^[a-z0-9][a-z0-9-]{0,127}$/u;
const labelPattern = /^[\p{L}\p{N}][\p{L}\p{N} .,'’()&_-]{0,63}$/u;
const base58 = '123456789ABCDEFGHJKLMNPQRSTUVWXYZabcdefghijkmnopqrstuvwxyz';
const addressPattern = /^[1-9A-HJ-NP-Za-km-z]{32,44}$/u;
const encoder = new TextEncoder();

function hasEvent(id) {
  return typeof id === 'string' && eventPattern.test(id) && getBoardWagerEvent(id)?.id === id;
}

function validAddress(address) {
  if (typeof address !== 'string' || !addressPattern.test(address)) return false;
  let value = 0n;
  for (const digit of address) value = value * 58n + BigInt(base58.indexOf(digit));
  const leadingZeros = /^1*/u.exec(address)[0].length;
  return value !== 0n && leadingZeros + Math.ceil(value.toString(16).length / 2) === 32;
}

function validExpiry(expiresAt, now) {
  if (typeof expiresAt !== 'string' || !/^\d{4}-\d{2}-\d{2}T\d{2}:\d{2}:\d{2}(?:\.\d{3})?Z$/u.test(expiresAt)) {
    return false;
  }
  const expiry = Date.parse(expiresAt);
  if (!Number.isSafeInteger(expiry) || expiry <= now) return false;
  const canonical = new Date(expiry).toISOString();
  return expiresAt === canonical || expiresAt === canonical.replace('.000Z', 'Z');
}

export function parseDevnetReporterRoster(input, eventId, now = Date.now()) {
  if (!Number.isSafeInteger(now) || !hasEvent(eventId)) return null;
  if (typeof input === 'string') {
    if (input.length > maxConfigBytes || encoder.encode(input).byteLength > maxConfigBytes) return null;
    try { input = JSON.parse(input); } catch { return null; }
  }
  if (!input || typeof input !== 'object' || Array.isArray(input) ||
      Object.keys(input).length !== fields.length || !fields.every(field => Object.hasOwn(input, field))) return null;

  const { format, label, reporters, eventIds, expiresAt } = input;
  if (format !== devnetReporterRosterFormat || input.network !== network || input.program !== PROOF_MARKET_PROGRAM ||
      typeof label !== 'string' || label.length > 64 || label.trim() !== label || !labelPattern.test(label) ||
      !Array.isArray(reporters) || reporters.length !== 3 || new Set(reporters).size !== 3 ||
      !Array.from(reporters).every(validAddress) || !Array.isArray(eventIds) || !eventIds.length ||
      eventIds.length > maxEvents || !eventIds.includes(eventId) || new Set(eventIds).size !== eventIds.length ||
      !Array.from(eventIds).every(hasEvent) || !validExpiry(expiresAt, now)) return null;

  return Object.freeze({ format, network, program: PROOF_MARKET_PROGRAM, label,
    reporters: Object.freeze([...reporters]), eventIds: Object.freeze([...eventIds]), expiresAt });
}

export function serveDevnetReporterRoster(request, input, now = Date.now()) {
  const headers = { 'Cache-Control': 'no-store' };
  if (request.method !== 'GET') {
    return new Response(null, { status: 405, headers: { ...headers, Allow: 'GET' } });
  }
  const params = new URL(request.url).searchParams;
  const event = params.get('event');
  if (params.size !== 1 || !event || !eventPattern.test(event)) {
    return Response.json({ status: 'invalid_request' }, { status: 400, headers });
  }
  if (!hasEvent(event)) return Response.json({ status: 'unsupported_event' }, { status: 404, headers });
  const roster = parseDevnetReporterRoster(input, event, now);
  return roster ? Response.json(roster, { headers }) :
    Response.json({ status: 'unavailable' }, { status: 404, headers });
}
