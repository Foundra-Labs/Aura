import { upcomingEvidenceLimit } from './aura-upcoming-evidence.mjs';

const wiki = 'https://en.wikipedia.org';
const api = `${wiki}/w/rest.php/v1`;
const license = 'https://creativecommons.org/licenses/by-sa/4.0/';
const decoder = new TextDecoder('utf-8', { fatal: true });
const positiveInteger = value => Number.isSafeInteger(value) && value > 0;

function timestamp(value) {
  const time = Date.parse(value);
  if (typeof value !== 'string' || !Number.isFinite(time) ||
      ![new Date(time).toISOString(), new Date(time).toISOString().replace('.000Z', 'Z')].includes(value)) {
    throw new Error('Expected an exact UTC timestamp for the Wikipedia record.');
  }
  return time;
}

export function readWikipediaRevision(bytes, source) {
  if (!(bytes instanceof Uint8Array) || !bytes.length || bytes.length > upcomingEvidenceLimit) {
    throw new Error('Expected a bounded Wikipedia revision response.');
  }
  const response = JSON.parse(decoder.decode(bytes));
  const page = response?.latest ? response : response?.page;
  const revision = response?.latest ?? response;
  if (page?.id !== source.pageId || page?.title !== source.title || response?.content_model !== 'wikitext' ||
      !positiveInteger(revision.id) || typeof response.source !== 'string' || !response.source.trim() ||
      ![license, `${license}deed.en`].includes(response.license?.url)) {
    throw new Error('The Wikipedia revision does not match the licensed page in the terms.');
  }
  return { id: revision.id, time: timestamp(revision.timestamp), wikitext: response.source };
}

export function createWikipediaSportsEvent({ id, leagueKey, leagueLabel, question, closesAt, resolvesAfter,
  captureThrough, source, fixture, ruleText, parser, minRevisionAt, replay }) {
  const close = timestamp(closesAt);
  const opens = timestamp(resolvesAfter);
  const earliest = timestamp(minRevisionAt);
  const ends = timestamp(captureThrough);
  if (close >= opens || opens > ends || earliest > ends ||
      !positiveInteger(source.pageId) || !positiveInteger(source.revisionId) ||
      !/^[a-f0-9]{64}$/u.test(source.snapshotSha256) || typeof source.title !== 'string' || !source.title.trim()) {
    throw new Error('Invalid Wikipedia schedule commitment.');
  }
  const pagePath = encodeURIComponent(source.title.replaceAll(' ', '_'));
  const ruleData = Object.freeze({
    parser,
    wikipediaPageId: source.pageId,
    wikipediaTitle: source.title,
    scheduleRevisionId: source.revisionId,
    scheduleSnapshotUrl: `${api}/revision/${source.revisionId}`,
    scheduleSnapshotSha256: source.snapshotSha256,
    sourcePageUrl: `${wiki}/wiki/${pagePath}`,
    sourceAttribution: 'English Wikipedia contributors',
    sourceLicense: 'CC BY-SA 4.0',
    sourceLicenseUrl: license,
    minRevisionAt,
    fixture: Object.freeze({ ...fixture }),
  });
  return Object.freeze({
    id, category: 'Sports', leagueKey, leagueLabel, question, closesAt, resolvesAfter, captureThrough,
    sourceLabel: `English Wikipedia contributors · ${source.title}`,
    sourceUrl: `${api}/page/${pagePath}`,
    rule: ruleText,
    ruleData,
    replay(bytes, { capturedAt = ends } = {}) {
      const revision = readWikipediaRevision(bytes, { pageId: ruleData.wikipediaPageId, title: ruleData.wikipediaTitle });
      if (revision.id < ruleData.scheduleRevisionId || revision.time < earliest ||
          revision.time > Math.min(ends, capturedAt)) return null;
      return replay(revision.wikitext);
    },
  });
}
