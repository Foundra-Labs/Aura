import assert from 'node:assert/strict';
import { mkdir, mkdtemp, readFile, readdir, rm, symlink } from 'node:fs/promises';
import { tmpdir } from 'node:os';
import { join } from 'node:path';
import { test } from 'node:test';
import { replayUpcomingEvidence } from '../pilot/aura-upcoming-evidence.mjs';
import { collectUpcomingEvidence } from './collect-upcoming-evidence.mjs';

const start = '2026-12-14T12:00:00Z';
const middle = '2026-12-14T13:00:00Z';
const end = '2026-12-14T14:00:00Z';
const maxBytes = 2 * 1024 * 1024;
const clock = (value = middle) => () => new Date(value);

function event(id, overrides = {}) {
  return {
    id,
    category: 'weather',
    question: 'Did the fixture resolve?',
    sourceLabel: 'Synthetic official-source fixture',
    sourceUrl: `https://example.test/${id}.json?edition=2026-12-14`,
    closesAt: '2026-12-14T11:00:00Z',
    resolvesAfter: start,
    captureThrough: end,
    rule: 'Synthetic rule',
    ruleData: { edition: '2026-12-14' },
    replay: async bytes => {
      const { final, value } = JSON.parse(new TextDecoder().decode(bytes));
      return final ? { verdict: 'yes', displayValue: String(value) } : null;
    },
    ...overrides,
  };
}

const final = value => Buffer.from(` { "final": true, "value": ${value} }\n`);
const archivePath = (directory, id) => join(directory, 'evidence', `${id}.json`);

async function scratch(t) {
  const directory = await mkdtemp(join(tmpdir(), 'aura-archive-test-'));
  t.after(() => rm(directory, { recursive: true, force: true }));
  return directory;
}

test('captures exact bounded bytes from the locked HTTPS URL, then keeps the existing file', async t => {
  const directory = await scratch(t);
  const eligible = event('official-example');
  const bytes = final(17);
  const outcomes = await collectUpcomingEvidence(directory, {
    events: [eligible],
    now: clock(),
    fetcher: async (url, options) => {
      assert.equal(url, eligible.sourceUrl);
      assert.equal(options.method, 'GET');
      assert.equal(options.redirect, 'error');
      assert.equal(options.credentials, 'omit');
      assert.match(options.headers['user-agent'], /Aura-Evidence/);
      assert.ok(options.signal instanceof AbortSignal);
      return new Response(bytes);
    },
  });
  assert.deepEqual(outcomes, [{ id: eligible.id, status: 'captured' }]);
  const saved = await readFile(archivePath(directory, eligible.id));
  const bundle = JSON.parse(saved);
  assert.deepEqual(Buffer.from(bundle.captureBase64, 'base64'), bytes);
  assert.equal(bundle.capturedAt, clock()().toISOString());
  assert.equal((await replayUpcomingEvidence(eligible, bundle)).displayValue, '17');

  assert.deepEqual(await collectUpcomingEvidence(directory, {
    events: [eligible],
    now: clock(),
    fetcher: () => assert.fail('Existing evidence must prevent a network request.'),
  }), [{ id: eligible.id, status: 'exists' }]);
  assert.deepEqual(await readFile(archivePath(directory, eligible.id)), saved);
});

test('waits for the inclusive collection window and both kinds of pending responses', async t => {
  const directory = await scratch(t);
  const eligible = event('due');
  const fetcher = t.mock.fn(async () => new Response('{}', { status: 404 }));
  for (const [date, status] of [
    ['2026-12-14T11:59:59.999Z', 'too-early'],
    ['2026-12-14T14:00:00.001Z', 'expired'],
    [start, 'pending'],
    [end, 'pending'],
  ]) {
    assert.deepEqual(await collectUpcomingEvidence(directory, {
      events: [eligible], now: clock(date), fetcher,
    }), [{ id: eligible.id, status }]);
  }
  assert.equal(fetcher.mock.callCount(), 2);
  assert.deepEqual(await readdir(directory), []);

  assert.deepEqual(await collectUpcomingEvidence(directory, {
    events: [eligible], now: clock(), fetcher: async () => new Response('{"final":false}'),
  }), [{ id: eligible.id, status: 'pending' }]);
  assert.deepEqual(await readdir(directory), []);

  assert.deepEqual(await collectUpcomingEvidence(directory, {
    events: [eligible], now: clock(), fetcher: async () => new Response(final(8)),
  }), [{ id: eligible.id, status: 'captured' }]);
});

test('stations that share the exact batch URL reuse one original capture', async t => {
  const directory = await scratch(t);
  const one = event('station-one');
  const two = event('station-two', { sourceUrl: one.sourceUrl, ruleData: { station: 'station-two' } });
  const fetcher = t.mock.fn(async () => new Response(final(21)));
  assert.deepEqual(await collectUpcomingEvidence(directory, {
    events: [one, two], now: clock(), fetcher,
  }), [one, two].map(({ id }) => ({ id, status: 'captured' })));
  assert.equal(fetcher.mock.callCount(), 1);
  const [first, second] = await Promise.all([one, two].map(async ({ id }) =>
    JSON.parse(await readFile(archivePath(directory, id), 'utf8'))));
  assert.equal(first.capturedAt, second.capturedAt);
  assert.equal(first.evidenceSha256, second.evidenceSha256);
  assert.notEqual(first.termsSha256, second.termsSha256);
});

test('rejects unsafe configuration and transport or validation failures independently', async t => {
  const directory = await scratch(t);
  const input = [
    event('../escape'),
    event('duplicate'),
    event('duplicate'),
    event('bad-url', { sourceUrl: 'http://example.test/edition.json' }),
    event('bad-time', { resolvesAfter: '2026-11-31T12:00:00Z' }),
    event('redirect'),
    event('redirected-response'),
    event('source-error'),
    event('oversized-header'),
    event('oversized-stream'),
    event('invalid-source'),
    event('good'),
  ];
  const fetcher = t.mock.fn(async url => {
    const id = new URL(url).pathname.slice(1, -5);
    switch (id) {
      case 'redirect':
        return Response.redirect('https://other.example.test');
      case 'redirected-response': {
        const response = new Response(final(7));
        Object.defineProperty(response, 'url', { value: 'https://other.example.test' });
        return response;
      }
      case 'source-error':
        return new Response('temporary error', { status: 503 });
      case 'oversized-header':
        return new Response(final(9), { headers: { 'content-length': String(maxBytes + 1) } });
      case 'oversized-stream':
        return new Response(Buffer.alloc(maxBytes + 1));
      case 'invalid-source':
        return new Response('body must not appear in outcome data');
      case 'good':
        return new Response(final(11));
      default:
        assert.fail(`Unexpected request for ${id}`);
    }
  });
  const outcomes = await collectUpcomingEvidence(directory, { events: input, now: clock(), fetcher });
  assert.equal(fetcher.mock.callCount(), 7);
  assert.ok(outcomes.slice(0, -1).every(item => item.status === 'failed'));
  assert.ok(outcomes.slice(0, 5).every(item => item.phase === 'event configuration'));
  assert.equal(outcomes.at(-2).phase, 'validate evidence');
  assert.equal(outcomes.at(-1).status, 'captured');
  assert.equal(JSON.stringify(outcomes).includes('body must not appear'), false);
  assert.deepEqual(await readdir(join(directory, 'evidence')), ['good.json']);
});

test('does not archive a fetch that finishes past the capture deadline', async t => {
  const directory = await scratch(t);
  const eligible = event('late-body');
  const times = [end, '2026-12-14T14:00:00.001Z'];
  assert.deepEqual(await collectUpcomingEvidence(directory, {
    events: [eligible],
    now: () => new Date(times.shift()),
    fetcher: async () => new Response(final(17)),
  }), [{ id: eligible.id, status: 'outside-window' }]);
  assert.deepEqual(await readdir(directory), []);
});

test('concurrent captures add exactly one complete record', async t => {
  const directory = await scratch(t);
  const bothReading = Promise.withResolvers();
  let requests = 0;
  const eligible = event('same-event');
  const run = value => collectUpcomingEvidence(directory, {
    events: [eligible],
    now: clock(),
    fetcher: async () => {
      if (++requests === 2) bothReading.resolve();
      await bothReading.promise;
      return new Response(final(value));
    },
  });
  const outcomes = (await Promise.all([run(10), run(20)])).flat();
  assert.deepEqual(outcomes.map(item => item.status).sort(), ['captured', 'exists']);
  const record = JSON.parse(await readFile(archivePath(directory, eligible.id)));
  assert.ok(['10', '20'].includes(record.displayValue));
  assert.deepEqual(await readdir(join(directory, 'evidence')), ['same-event.json']);
});

test('rejects an evidence directory symlink without touching its target', async t => {
  const directory = await scratch(t);
  const external = join(directory, 'external');
  await mkdir(external);
  await symlink(external, join(directory, 'evidence'));
  await assert.rejects(collectUpcomingEvidence(directory, {
    events: [event('unexpected')], now: clock(), fetcher: () => assert.fail('Unexpected request.'),
  }), /Archive evidence path is not a directory/);
  assert.deepEqual(await readdir(external), []);
});
