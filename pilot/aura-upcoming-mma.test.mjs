import assert from 'node:assert/strict';
import { createHash } from 'node:crypto';
import { readFile } from 'node:fs/promises';
import { join } from 'node:path';
import test from 'node:test';
import { isMmaBoutScheduled, mmaEvents, replayMmaBout } from './aura-upcoming-mma.mjs';
import { readWikipediaRevision } from './aura-wikipedia-sports.mjs';

const [event] = mmaEvents;
const { fixture } = event.ruleData;
const title = 'UFC 335';
const yesFighter = '[[Charles Oliveira]] (c)';
const noFighter = '[[Diego Lopes (fighter)|Diego Lopes]]';
const license = 'https://creativecommons.org/licenses/by-sa/4.0/deed.en';

function bout({ first = yesFighter, second = noFighter, relation = 'def.', method = 'Decision (unanimous)',
  round = '5', elapsed = '5:00', notes = '' } = {}) {
  return `{{MMAevent bout\n|Lightweight\n|${first}\n|${relation}\n|${second}\n|${method}\n|${round}\n|${elapsed}\n|${notes}\n}}`;
}

function page({ name = title, date = '2026|12|12', venue = 'T-Mobile Arena', section = 'Results', rows = [bout()] } = {}) {
  return `{{Infobox MMA event\n|name= ${name}: synthetic fixture\n|date= {{start date|${date}}}\n|venue= [[${venue}]]\n}}\n\n` +
    `==${section}==\n{{MMAevent}}\n{{MMAevent card|Main card}}\n${rows.join('\n')}\n{{MMAevent end}}\n\n==References==\n`;
}

function revision({ source = page(), timestamp = '2026-12-13T06:00:00Z', pageId = event.ruleData.wikipediaPageId,
  id = event.ruleData.scheduleRevisionId + 1, licenseUrl = license } = {}) {
  return new TextEncoder().encode(JSON.stringify({ id, timestamp, page: { id: pageId, title },
    content_model: 'wikitext', source, license: { url: licenseUrl } }));
}

test('MMA opens four fixed bouts with distinct identities and venue-local cutoffs', () => {
  assert.ok(Object.isFrozen(mmaEvents));
  assert.deepEqual(mmaEvents.map(item => item.id), [
    'mma-2026-12-12-oliveira-lopes', 'mma-2026-12-12-pereira-pavlovich',
    'mma-2027-01-30-van-kape', 'mma-2027-01-30-prates-morales',
  ]);
  assert.deepEqual(mmaEvents.map(item => item.closesAt), [
    '2026-12-12T08:00:00Z', '2026-12-12T08:00:00Z', '2027-01-30T05:00:00Z', '2027-01-30T05:00:00Z',
  ]);
  assert.equal(fixture.predictedFighterPageId, 27167974);
  assert.equal(fixture.opponentFighterPageId, 76012888);
  for (const item of mmaEvents) {
    assert.equal(item.leagueKey, 'mma');
    assert.match(item.sourceUrl, /^https:\/\/en\.wikipedia\.org\/w\/rest\.php\/v1\/page\/UFC_33[56]$/u);
    assert.match(item.ruleData.scheduleSnapshotUrl, /\/revision\/\d+$/u);
    assert.equal(item.ruleData.sourceLicense, 'CC BY-SA 4.0');
  }
});

test('an exact named fighter win or loss replays, including piped links and champion markup', () => {
  assert.deepEqual(event.replay(revision()), { verdict: 'yes', displayValue: 'Charles Oliveira won by Decision (unanimous)' });
  const reversed = page({ rows: [bout({ first: noFighter, second: yesFighter, method: 'KO (punch)', round: '1', elapsed: '2:34' })] });
  assert.deepEqual(event.replay(revision({ source: reversed })), { verdict: 'no', displayValue: 'Diego Lopes won by KO (punch)' });
});

test('the announced fight card is a schedule only, with no replay before results', () => {
  const schedule = page({ section: 'Fight card', rows: [bout({ relation: 'vs.', method: '', round: '', elapsed: '' })] });
  assert.ok(isMmaBoutScheduled(schedule, fixture));
  assert.equal(isMmaBoutScheduled(page(), fixture), false);
  assert.equal(event.replay(revision({ source: schedule })), null);
  assert.equal(event.replay(revision({ timestamp: '2026-12-12T23:59:59Z' })), null);
  assert.equal(event.replay(revision({ timestamp: '2026-12-21T08:00:01Z' })), null);
  assert.equal(event.replay(revision({ id: event.ruleData.scheduleRevisionId - 1 })), null);
});

test('draw, no contest, overturned result, replacements, and ambiguous tables stay unresolved', () => {
  for (const source of [
    page({ rows: [] }),
    page({ rows: [bout({ relation: 'vs.', method: 'Technical Draw' })] }),
    page({ rows: [bout({ method: 'No Contest (accidental foul)' })] }),
    page({ rows: [bout({ notes: 'Later overturned to a no contest.' })] }),
    page({ rows: [bout({ second: '[[Replacement fighter|Diego Lopes]]' })] }),
    page({ rows: [bout(), bout({ first: noFighter, second: yesFighter })] }),
    page({ rows: [bout(), '{{MMAevent bout\n|Lightweight\n|' + yesFighter + '\n|def.\n|' + noFighter + '\n}}'] }),
    page({ rows: [bout({ elapsed: '5:01' })] }),
    page({ rows: [`<!--\n${bout()}\n-->`] }),
    page({ date: '2026|12|13' }),
    page({ venue: 'Moved Arena' }),
    page({ name: 'UFC 350' }),
    page().replace('|date=', '|date= {{start date and age|2026|12|13}}\n|date='),
    `${page()}\n==Results==\n${bout()}`,
  ]) assert.equal(replayMmaBout(source, fixture), null);
  assert.throws(() => event.replay(revision({ pageId: 7 })), /licensed page/);
  assert.throws(() => event.replay(revision({ licenseUrl: 'https://example.test/' })), /licensed page/);
});

const captures = process.env.AURA_MMA_REVISION_DIR;
test('exact Wikimedia schedule bytes and a historical decisive result replay', { skip: !captures }, async () => {
  for (const item of mmaEvents) {
    const terms = item.ruleData;
    const bytes = await readFile(join(captures, `mma-revision-${terms.scheduleRevisionId}.json`));
    assert.equal(createHash('sha256').update(bytes).digest('hex'), terms.scheduleSnapshotSha256);
    const record = readWikipediaRevision(bytes, { pageId: terms.wikipediaPageId, title: terms.wikipediaTitle });
    assert.equal(record.id, terms.scheduleRevisionId);
    assert.ok(isMmaBoutScheduled(record.wikitext, terms.fixture), item.id);
    assert.equal(item.replay(bytes), null);
  }
  const bytes = await readFile(join(captures, 'mma-revision-1379368035.json'));
  assert.equal(createHash('sha256').update(bytes).digest('hex'), '80e4ddf2a7ceaa767e1facc84b8a08b7ea52a0060c7ef12029bb329afb1d4d7f');
  const history = readWikipediaRevision(bytes, { pageId: 80893887, title: 'UFC 323' });
  assert.equal(history.id, 1379368035);
  assert.deepEqual(replayMmaBout(history.wikitext, {
    eventName: 'UFC 323', date: '2025-12-06', venue: 'T-Mobile Arena', predictedFighter: 'Petr Yan',
    predictedFighterName: 'Petr Yan', opponentFighter: 'Merab Dvalishvili', opponentFighterName: 'Merab Dvalishvili',
  }), { verdict: 'yes', displayValue: 'Petr Yan won by Decision (unanimous) (49–46, 49–46, 48–47)' });
});
