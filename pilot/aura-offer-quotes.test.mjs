import assert from 'node:assert/strict';
import { readFileSync } from 'node:fs';
import { DatabaseSync } from 'node:sqlite';
import { test } from 'node:test';
import { createOfferQuotesRoute, offerQuotesPath } from './aura-offer-quotes.mjs';

const origin = 'https://markets.foundraaura.example';
const start = Date.parse('2026-12-11T12:00:00Z');
const iso = time => new Date(time).toISOString();
const firstMaker = 'A'.repeat(32);
const nextMaker = 'B'.repeat(32);
const termsHash = 'c'.repeat(64);
const digest = id => id.toString(16).padStart(64, '0');

function sqliteD1(connection) {
  return {
    prepare(sql) {
      const statement = connection.prepare(sql);
      return {
        bind(...parameters) {
          const execute = () => {
            if (statement.columns().length) return {
              success: true, results: statement.all(...parameters),
            };
            return { success: true, results: [], meta: statement.run(...parameters) };
          };
          return { execute, all: async () => execute() };
        },
      };
    },
    async batch(statements) {
      connection.exec('BEGIN IMMEDIATE');
      try {
        const result = statements.map(statement => statement.execute());
        connection.exec('COMMIT');
        return result;
      } catch (error) {
        connection.exec('ROLLBACK');
        throw error;
      }
    },
  };
}

function harness({ reject = false } = {}) {
  const connection = new DatabaseSync(':memory:');
  connection.exec(readFileSync(new URL('./aura-offer-quotes.sql', import.meta.url), 'utf8'));
  let time = start;
  let verifications = 0;
  const route = createOfferQuotesRoute({
    db: sqliteD1(connection),
    now: () => time,
    async verifyOffer(invite, approval) {
      verifications++;
      if (reject || approval.privateApproval !== 'original approval bytes') throw new Error('Private failure detail');
      return invite;
    },
  });
  return { route, connection, moveTo: value => { time = value; }, verifications: () => verifications };
}

function verified(id, overrides = {}) {
  return {
    eventId: 'weather-us-ak-2026-12-13', eventTermsSha256: termsHash,
    yesStake: '120000', noStake: '280000', maker: firstMaker, approvalId: digest(id),
    closesAt: iso(start + 180_000), ...overrides,
  };
}

function post(invite, headers = {}) {
  return new Request(origin + offerQuotesPath, {
    method: 'POST',
    headers: { Origin: origin, 'Content-Type': 'application/json; charset=utf-8', ...headers },
    body: JSON.stringify({ invite, approval: { privateApproval: 'original approval bytes' } }),
  });
}

function get(route) {
  return route(new Request(origin + offerQuotesPath)).then(async result => {
    assert.equal(result.status, 200);
    return result.json();
  });
}

test('returns an honest empty feed and exposes only the newest unexpired public fields per event', async () => {
  const { route, connection, moveTo, verifications } = harness();
  assert.deepEqual(await get(route), {
    format: 'foundra-aura/offer-quotes/v1', network: 'solana:devnet', status: 'fresh', quotes: [],
  });
  assert.equal(verifications(), 0);
  assert.equal((await route(post(verified(1)))).status, 201);
  moveTo(start + 1000);
  const second = await route(post(verified(2, { yesStake: '130000', noStake: '270000', maker: nextMaker })));
  const projected = {
    eventId: 'weather-us-ak-2026-12-13', eventTermsSha256: termsHash,
    yesStake: '130000', noStake: '270000', observedAt: iso(start + 1000), expiresAt: iso(start + 46000),
  };
  assert.equal(second.status, 201);
  assert.deepEqual(await second.json(), { status: 'published', quote: projected });
  assert.deepEqual((await get(route)).quotes, [projected]);
  assert.equal(verifications(), 2);

  const stored = connection.prepare('SELECT * FROM aura_offer_quotes').all();
  assert.equal(stored.length, 2);
  assert.match(stored[0].maker_key, /^[0-9a-f]{64}$/);
  assert.ok(!JSON.stringify(stored).includes(firstMaker));
  assert.ok(!JSON.stringify(stored).includes('original approval bytes'));
  moveTo(start + 46_000);
  assert.deepEqual((await get(route)).quotes, []);
  assert.equal(verifications(), 2);
});

test('makes concurrent retries idempotent and retains expired approval digests until event close', async () => {
  const { route, connection, moveTo } = harness();
  const proposal = verified(1, { closesAt: iso(start + 50_000) });
  const responses = await Promise.all([route(post(proposal)), route(post(proposal))]);
  assert.deepEqual(responses.map(response => response.status).sort(), [200, 201]);
  const [first, second] = await Promise.all(responses.map(response => response.json()));
  assert.deepEqual(first, second);
  assert.equal(first.quote.expiresAt, iso(start + 45_000));
  moveTo(start + 10_000);
  const retry = await route(post(proposal));
  assert.equal(retry.status, 200);
  assert.deepEqual(await retry.json(), first);

  moveTo(start + 45_000);
  assert.equal((await route(post(proposal))).status, 409);
  assert.deepEqual((await get(route)).quotes, []);
  assert.equal(connection.prepare('SELECT COUNT(*) AS count FROM aura_offer_quotes').get().count, 1);
  const clamped = await route(post(verified(2, { closesAt: iso(start + 50_000) })));
  assert.equal(clamped.status, 201);
  assert.equal((await clamped.json()).quote.expiresAt, iso(start + 50_000));

  moveTo(start + 50_000);
  assert.equal((await route(post(proposal))).status, 409);
  assert.equal((await route(post(verified(3)))).status, 201);
  assert.equal(connection.prepare('SELECT COUNT(*) AS count FROM aura_offer_quotes').get().count, 1);
});

test('bounds reads, retained rows, cleanup and writes per maker', async () => {
  const { route, connection, moveTo } = harness();
  for (const id of [1, 2, 3]) assert.equal((await route(post(verified(id)))).status, 201);
  assert.equal((await route(post(verified(4)))).status, 429);
  assert.equal((await route(post(verified(1)))).status, 200);
  moveTo(start + 60_000);
  assert.equal((await route(post(verified(4)))).status, 201);

  connection.exec('DELETE FROM aura_offer_quotes');
  const seed = connection.prepare('INSERT INTO aura_offer_quotes VALUES (?, ?, ?, ?, ?, ?, ?, ?, ?)');
  for (let id = 1; id <= 2048; id++) {
    seed.run(digest(id), 'event-' + id, termsHash, '1', '1', 'd'.repeat(64),
      start + 60_000, start + 105_000, start + 110_000);
  }
  assert.equal((await get(route)).quotes.length, 64);
  assert.equal((await route(post(verified(2049, { maker: nextMaker })))).status, 429);
  moveTo(start + 110_000);
  assert.equal((await route(post(verified(2049, { maker: nextMaker })))).status, 201);
  assert.equal(connection.prepare('SELECT COUNT(*) AS count FROM aura_offer_quotes').get().count, 2048 - 128 + 1);
});

test('rejects bad origins, envelopes, verifier outputs and unavailable storage without exposing internals', async () => {
  const { route, connection, verifications } = harness();
  assert.equal((await route(post(verified(1), { Origin: 'https://elsewhere.example' }))).status, 403);
  assert.equal((await route(post(verified(1), { 'Content-Type': 'text/plain' }))).status, 415);
  assert.equal((await route(new Request(origin + offerQuotesPath + '?maker=x'))).status, 400);
  assert.equal((await route(new Request(origin + offerQuotesPath, { method: 'PUT' }))).status, 405);
  const oversized = verified(1, { privateUnbounded: 'x'.repeat(16 * 1024) });
  assert.equal((await route(post(oversized))).status, 400);
  assert.equal(verifications(), 0);
  assert.equal((await route(post(verified(1, { yesStake: '18446744073709551615' })))).status, 422);
  assert.equal(connection.prepare('SELECT COUNT(*) AS count FROM aura_offer_quotes').get().count, 0);

  const rejecting = harness({ reject: true }).route;
  const refusal = await rejecting(post(verified(1)));
  assert.equal(refusal.status, 422);
  assert.ok(!(await refusal.text()).includes('Private failure detail'));

  const missing = createOfferQuotesRoute({});
  const unavailable = await missing(new Request(origin + offerQuotesPath));
  assert.equal(unavailable.status, 503);
  assert.equal((await unavailable.json()).status, 'unavailable');
  assert.equal((await missing(post(verified(1)))).status, 503);
});
