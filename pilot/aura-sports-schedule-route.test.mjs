import test from 'node:test';
import assert from 'node:assert/strict';
import { makeBoard } from './aura-sports-board.mjs';
import { serveSportsSchedule, sportsSchedulePath } from './aura-sports-schedule-route.mjs';

const asOf = '2026-12-09T04:00:00.000Z';
const nextDay = '2026-12-10T04:00:00.000Z';
const endpoint = 'https://aura.example' + sportsSchedulePath;
const read = (value, options) => serveSportsSchedule(new Request(endpoint), async () => value, options);
const sourceBoard = async (development = false) => makeBoard({
  asOf, development, apiKey: 'private_fixture_key', wait: async () => {},
  fetchImpl: async url => {
    const leagueId = url.searchParams.get('id');
    if (leagueId === '5789') return new Response('private provider error', {status: 403});
    if (leagueId === '4516') return Response.json({events: null});
    if (leagueId === '4443') return Response.json({events: null, error: 'key=private'});
    return Response.json({events: Array.from({length: 24}, (_, i) => ({
      idLeague: leagueId, idEvent: String(i + 100), strTimestamp: nextDay, strEvent: 'Match ' + i,
    }))});
  },
});

test('the complete collector/render contract keeps mixed coverage, the cap and the original capture time', async () => {
  const board = await sourceBoard();
  const response = await read(board);
  assert.equal(response.status, 200);
  assert.equal(response.headers.get('cache-control'), 'no-store');
  assert.deepEqual(await response.json(), board);
  assert.equal(board.categories.find(c => c.id === 'nfl').events.length, 20);
  assert.equal(board.categories.find(c => c.id === 'ncaa').status, 'partial');
  assert.equal(board.categories.find(c => c.id === 'wnba').status, 'ok');
  assert.equal(board.categories.find(c => c.id === 'mma').status, 'unavailable');
  assert.deepEqual(board.categories.find(c => c.id === 'mma').feeds[0].warnings, ['invalid_response']);
});

test('only an explicit local opt-in can read development mode', async () => {
  const board = await sourceBoard(true);
  assert.equal((await read(board)).status, 503);
  assert.equal((await read(board, {allowDevelopment: 'true'})).status, 503);
  const local = await read(board, {allowDevelopment: true});
  assert.equal(local.status, 200);
  assert.deepEqual(await local.json(), board);
  board.mode = 'production';
  assert.equal((await read(board)).status, 503);
});

test('only schedule fields reach a client; canonical labels come from the league registry', async () => {
  const board = await sourceBoard();
  const expected = structuredClone(board);
  board.extra = {raw: 'private'};
  board.categories[0].state = 'private';
  board.categories[0].feeds[0].url = 'private';
  board.categories[0].feeds[0].label = 'legacy display name';
  board.categories[0].events[0].score = 'private';
  board.categories[0].events[0].proof = 'private';
  const response = await read(board);
  assert.equal(response.status, 200);
  assert.deepEqual(await response.json(), expected);
});

test('query, method and other paths never consult the backing store', async () => {
  let count = 0;
  const reader = () => { count += 1; return null; };
  for (const [url, method, code] of [
    [endpoint + '?event=45', 'GET', 400], [endpoint + '?', 'GET', 400],
    [endpoint, 'POST', 405], [endpoint, 'HEAD', 405], [endpoint + '/other', 'GET', 404],
  ]) {
    const response = await serveSportsSchedule(new Request(url, {method}), reader);
    assert.equal(response.status, code);
    assert.equal(response.headers.get('cache-control'), 'no-store');
    if (code === 405) assert.equal(response.headers.get('allow'), 'GET');
  }
  assert.equal(count, 0);
});

test('unavailable store, invalid dates, event ordering, invalid status and vendor errors fail closed', async () => {
  const good = await sourceBoard();
  for (const transform of [
    () => null,
    () => ({events: [], error: 'sensitive upstream details'}),
    b => ({...b, schemaVersion: 2}),
    b => ({...b, mode: 'sandbox'}),
    b => ({...b, asOf: '2026-02-30T04:00:00.000Z'}),
    b => ({...b, categories: b.categories.slice(0, 7)}),
    b => { b.categories[1] = b.categories[0]; return b; },
    b => { b.categories[0].feeds[0].leagueId = '4443'; return b; },
    b => { b.categories[0].events[0].id = 'thesportsdb:4443:100'; return b; },
    b => { b.categories[0].events[0].startUtc = asOf; return b; },
    b => { b.categories[0].events.reverse(); return b; },
    b => { b.categories[0].events[1].id = b.categories[0].events[0].id; return b; },
    b => { b.categories.at(-1).status = 'ok'; return b; },
    b => { b.categories.at(-1).feeds[0].warnings[0] = 'key=private'; return b; },
    b => { b.categories[0].events.push(b.categories[0].events[0]); return b; },
  ]) {
    const response = await read(transform(structuredClone(good)));
    assert.equal(response.status, 503);
    assert.deepEqual(await response.json(), {error: 'The sports schedule is unavailable.'});
  }
  for (const reader of [undefined, async () => { throw new Error('key=private'); }]) {
    const response = await serveSportsSchedule(new Request(endpoint), reader);
    assert.equal(response.status, 503);
    assert.equal((await response.text()).includes('private'), false);
  }
});

