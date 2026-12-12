import assert from 'node:assert/strict';
import { createHash } from 'node:crypto';
import { test } from 'node:test';
import {
  boardEventOpen,
  boardWagerDeadlines,
  getBoardWagerEvent,
  makeBoardWagerTerms,
  readBoardWagerTerms,
  replayBoardWagerEvidence,
} from './aura-board-wager.mjs';
import { createUpcomingEvidence, upcomingTerms, upcomingTermsSha256 } from './aura-upcoming-evidence.mjs';

const event = getBoardWagerEvent('anchorage-panc-temperature-2026-12-14');
const encode = input => new TextEncoder().encode(input);
const hash = input => createHash('sha256').update(input).digest('hex');

test('recognizes only exact registry terms and preserves legacy or non-board documents', async () => {
  assert.equal(getBoardWagerEvent('unknown-real-pick'), null);
  const terms = await makeBoardWagerTerms(event);
  const expectedTermsHash = await upcomingTermsSha256(event);
  assert.equal(terms, JSON.stringify({
    format: 'foundra-aura/board-wager/v1',
    event: upcomingTerms(event),
    eventTermsSha256: expectedTermsHash,
    pricing: { version: 1, mode: 'custom' },
  }));
  assert.deepEqual(await readBoardWagerTerms(terms), { event, termsSha256: expectedTermsHash });
  assert.deepEqual(await readBoardWagerTerms(encode(terms)), { event, termsSha256: expectedTermsHash });
  assert.equal(await readBoardWagerTerms('Two-wallet custom terms'), null);
  assert.equal(await readBoardWagerTerms('{"format":"legacy-terms/v1"}'), null);
  assert.equal(await readBoardWagerTerms(Uint8Array.of(0xFF)), null);

  const altered = JSON.parse(terms);
  altered.event.sourceUrl = 'https://example.com/result';
  await assert.rejects(readBoardWagerTerms(JSON.stringify(altered)), /canonical public event/);
  altered.event.id = 'unknown-real-pick';
  await assert.rejects(readBoardWagerTerms(JSON.stringify(altered)), /unknown/);
  await assert.rejects(readBoardWagerTerms(terms.slice(0, -1)), /canonical JSON/);
  await assert.rejects(readBoardWagerTerms(terms + '\n'), /canonical public event/);
  await assert.rejects(readBoardWagerTerms(encode('\uFEFF' + terms)), /canonical JSON/);
  await assert.rejects(makeBoardWagerTerms({ ...event, rule: 'Choose Yes' }), /registry/);
});

test('plans deterministic u64 slots from an open board event with ten minutes of runway', () => {
  const now = Date.parse(event.closesAt) - 10 * 60_000;
  const slot = 1_000_000n;
  assert.equal(boardEventOpen(event, now), true);
  assert.equal(boardEventOpen(event, now + 1), false);
  assert.equal(boardEventOpen(event, Date.parse(event.closesAt)), false);
  assert.equal(boardEventOpen(null, now), false);
  assert.equal(boardEventOpen({ ...event, closesAt: event.resolvesAfter }, now), false);
  const plan = boardWagerDeadlines(event, slot, now);
  const resolveIn = Date.parse(event.resolvesAfter) - now;
  const reportIn = Date.parse(event.captureThrough) - now + 60 * 60_000;
  assert.deepEqual(plan, {
    acceptBy: slot + 750n,
    cutoff: slot + BigInt(Math.ceil(resolveIn / 400)),
    reportBy: slot + BigInt(Math.ceil(reportIn / 300)),
  });
  assert.ok(plan.acceptBy < plan.cutoff && plan.cutoff < plan.reportBy);
  assert.deepEqual(boardWagerDeadlines(event, Number(slot), now), plan);
  assert.deepEqual(boardWagerDeadlines(event, slot, now - 1), {
    acceptBy: plan.acceptBy, cutoff: plan.cutoff + 1n, reportBy: plan.reportBy + 1n,
  });
  assert.throws(() => boardWagerDeadlines(event, slot, now + 1), /at least 10 minutes/);
  assert.throws(() => boardWagerDeadlines(event, -1n, now), /u64/);
  assert.throws(() => boardWagerDeadlines(event, (1n << 64n) - 1n, now), /slot range/);
  assert.throws(() => boardWagerDeadlines(event, 1.5, now), /slot integer/);
});

test('replays exact original archived bytes only after the registered evidence window opens', async () => {
  const board = await readBoardWagerTerms(await makeBoardWagerTerms(event));
  const synthetic = encode(JSON.stringify({
    type: 'Feature',
    id: event.sourceUrl,
    properties: {
      station: event.ruleData.stationUrl,
      timestamp: event.ruleData.sourceTimestamp,
      rawMessage: 'PANC 142053Z M05/M07 RMK AO2 T10501072',
    },
  }));
  const resolvesAt = Date.parse(event.resolvesAfter);
  const archive = await createUpcomingEvidence(event, synthetic, new Date(resolvesAt).toISOString());
  const archiveBytes = encode(JSON.stringify(archive, null, 2) + '\n');
  const verdict = await replayBoardWagerEvidence(board, archiveBytes, { now: resolvesAt });
  assert.deepEqual(verdict, { verdict: 'yes', displayValue: '−5.0 °C', evidenceSha256: hash(archiveBytes) });
  assert.notEqual(verdict.evidenceSha256, archive.evidenceSha256);
  const compact = encode(JSON.stringify(archive));
  assert.equal((await replayBoardWagerEvidence(board, compact, { now: resolvesAt })).evidenceSha256, hash(compact));
  assert.notEqual(verdict.evidenceSha256, hash(compact));
  await assert.rejects(replayBoardWagerEvidence(board, encode(JSON.stringify(archive, null, 4)), { now: resolvesAt }),
    /archive encoding/);
  await assert.rejects(replayBoardWagerEvidence(board, archiveBytes, { now: resolvesAt - 1 }), /waiting/);
  await assert.rejects(replayBoardWagerEvidence({ ...board, termsSha256: '0'.repeat(64) }, archiveBytes, {
    now: resolvesAt,
  }), /locked public event/);
  await assert.rejects(replayBoardWagerEvidence(board, encode(JSON.stringify({ ...archive, verdict: 'no' })), {
    now: resolvesAt,
  }), /independent replay/);
  await assert.rejects(replayBoardWagerEvidence(board, encode(JSON.stringify({
    ...archive, terms: { ...archive.terms, sourceUrl: 'https://example.com/' },
  })), { now: resolvesAt }), /locked event terms/);
  await assert.rejects(replayBoardWagerEvidence(board, new Uint8Array(3 * 1024 * 1024), {
    now: resolvesAt,
  }), /archive size/);
});
