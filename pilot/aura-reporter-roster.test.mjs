import assert from 'node:assert/strict';
import test from 'node:test';
import { getAddressDecoder } from '@solana/addresses';
import worker from './aura-market-worker.mjs';
import { PROOF_MARKET_PROGRAM } from './aura-market-deployment.js';
import { devnetReporterRosterFormat, devnetReporterRosterPath, parseDevnetReporterRoster,
  serveDevnetReporterRoster } from './aura-reporter-roster.mjs';

const eventId = 'anchorage-panc-temperature-2026-12-14';
const otherEventId = 'senate-roll-calls-2026-12-14-16';
const now = Date.parse('2026-12-11T12:00:00Z');
const reporters = [1, 2, 3].map(byte => getAddressDecoder().decode(new Uint8Array(32).fill(byte)));
const roster = {
  format: devnetReporterRosterFormat,
  network: 'solana:devnet',
  program: PROOF_MARKET_PROGRAM,
  label: 'Aura Test Reporters',
  reporters,
  eventIds: [eventId],
  expiresAt: '2026-12-21T00:00:00Z',
};
const url = 'https://example.test' + devnetReporterRosterPath;
const request = (query = '?event=' + eventId, method = 'GET') => new Request(url + query, { method });

test('parse accepts matching raw server JSON and browser response, preserving order', () => {
  const parsed = parseDevnetReporterRoster(JSON.stringify(roster), eventId, now);
  assert.deepEqual(parsed, roster);
  assert.deepEqual(parseDevnetReporterRoster(parsed, eventId, now), roster);
  assert.notEqual(parsed.reporters, reporters);
  assert.ok(Object.isFrozen(parsed.reporters));
  assert.ok(Object.isFrozen(parsed.eventIds));
  assert.equal(parseDevnetReporterRoster(roster, otherEventId, now), null);
});

test('rejects unbounded, invalid, foreign-network, wrong-program, expired, or ambiguous configuration', () => {
  const bad = [
    undefined,
    '{',
    JSON.stringify(roster).padEnd(8_193),
    { ...roster, format: 'unexpected' },
    { ...roster, network: 'solana:mainnet' },
    { ...roster, program: reporters[0] },
    { ...roster, label: ' Aura Test Reporters' },
    { ...roster, label: 'x'.repeat(65) },
    { ...roster, label: 'Unexpected\nline' },
    { ...roster, privateKey: 'invalid-extra-field' },
    { ...roster, eventIds: [eventId, 'unknown-event'] },
    { ...roster, eventIds: [eventId, eventId] },
    { ...roster, eventIds: new Array(65).fill(eventId) },
    { ...roster, expiresAt: '2026-12-11T12:00:00Z' },
    { ...roster, expiresAt: '2027-02-30T05:30:00Z' },
    { ...roster, expiresAt: '2026-12-21T00:00:00+00:00' },
  ];
  for (const input of bad) assert.equal(parseDevnetReporterRoster(input, eventId, now), null);
  assert.equal(parseDevnetReporterRoster(roster, eventId, NaN), null);
});

test('requires exactly three distinct canonical nonzero 32-byte Solana addresses', () => {
  const invalidReporters = [
    reporters.slice(1),
    [...reporters, reporters[0]],
    [reporters[0], reporters[1], reporters[0]],
    ['1'.repeat(32), ...reporters.slice(1)],
    ['z'.repeat(44), ...reporters.slice(1)],
    ['1' + reporters[0], ...reporters.slice(1)],
    [reporters[0], reporters[1], { privateKey: 'wrong type' }],
  ];
  for (const list of invalidReporters) {
    assert.equal(parseDevnetReporterRoster({ ...roster, reporters: list }, eventId, now), null);
  }
});

test('route serves only public fields and fails closed with no cache or raw config exposure', async () => {
  const allowed = serveDevnetReporterRoster(request(), JSON.stringify(roster), now);
  assert.equal(allowed.status, 200);
  assert.equal(allowed.headers.get('Cache-Control'), 'no-store');
  assert.deepEqual(await allowed.json(), roster);

  for (const input of [undefined, '{}', JSON.stringify({ ...roster, privateKey: 'synthetic-private-data' })]) {
    const missing = serveDevnetReporterRoster(request(), input, now);
    assert.equal(missing.status, 404);
    assert.equal(missing.headers.get('Cache-Control'), 'no-store');
    assert.deepEqual(await missing.json(), { status: 'unavailable' });
  }
  const unsupported = serveDevnetReporterRoster(request('?event=unknown-event'), roster, now);
  assert.equal(unsupported.status, 404);
  assert.deepEqual(await unsupported.json(), { status: 'unsupported_event' });
  assert.equal(serveDevnetReporterRoster(request('?event=' + otherEventId), roster, now).status, 404);
  for (const query of ['', '?event=', '?id=' + eventId, `?event=${eventId}&event=${eventId}`]) {
    assert.equal(serveDevnetReporterRoster(request(query), roster, now).status, 400);
  }
  const invalidMethod = serveDevnetReporterRoster(request(undefined, 'POST'), roster, now);
  assert.equal(invalidMethod.status, 405);
  assert.equal(invalidMethod.headers.get('Allow'), 'GET');
});

test('deployed Worker route requires explicit configuration and does not call asset or RPC handlers', async () => {
  const env = { ASSETS: { fetch: () => assert.fail('Roster requests must not fetch assets.') } };
  const missing = await worker.fetch(request(), env);
  assert.equal(missing.status, 404);
  assert.deepEqual(await missing.json(), { status: 'unavailable' });
  const active = { ...roster, expiresAt: new Date(Date.now() + 60_000).toISOString() };
  const configured = await worker.fetch(request(), { ...env, AURA_DEVNET_REPORTER_ROSTER: JSON.stringify(active) });
  assert.equal(configured.status, 200);
  assert.deepEqual(await configured.json(), active);
});
