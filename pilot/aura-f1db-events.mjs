const api = 'https://api.github.com/repos/f1db/f1db';
const raw = 'https://raw.githubusercontent.com/f1db/f1db';
const sourceUrl = api + '/releases/latest';
const scheduleCommit = 'be0925ba638aae1cf02879948f8c54029ee67043';
const archiveFormat = 'foundra-aura/f1db-race-release/v1';
const limits = Object.freeze({ release: 128 * 1024, ref: 8 * 1024, tag: 16 * 1024,
  race: 8 * 1024, grid: 64 * 1024, results: 64 * 1024 });
const archiveLimit = 400 * 1024;
const hashPattern = /^[0-9a-f]{40}$/u;
const slug = /^[a-z0-9]+(?:-[a-z0-9]+)*$/u;
const rank = /^[1-9][0-9]{0,2}$/u;
const classifications = new Set(['DNF', 'DNS', 'DSQ', 'DQ', 'NC', 'EX', 'WD', 'DNQ', 'DNP']);
const labels = Object.freeze({ 'red-bull': 'Red Bull', mclaren: 'McLaren', mercedes: 'Mercedes', ferrari: 'Ferrari' });
const decoder = new TextDecoder('utf-8', { fatal: true });
const encoder = new TextEncoder();
const specs = [
  ['bahrain', 'Bahrain', 'bahrain', 1, 1173, '2027-03-14', 'Asia/Bahrain', 'ferrari',
    '2027-03-13T21:00:00Z', '2027-03-14T21:00:00Z', '1e11a72c6944b3a09436137168e5a866ef4c73dae56c3fd250ea61ee875a0489'],
  ['saudi-arabia', 'Saudi Arabian', 'jeddah', 2, 1174, '2027-03-21', 'Asia/Riyadh', 'mclaren',
    '2027-03-20T21:00:00Z', '2027-03-21T21:00:00Z', 'e76c37baa641ac5ac600cb3de10f5effb32516ee97f9efad0a8923f8150d9442'],
  ['australia', 'Australian', 'melbourne', 3, 1175, '2027-04-04', 'Australia/Melbourne', 'mercedes',
    '2027-04-03T13:00:00Z', '2027-04-04T14:00:00Z', '40d9d67c778b3a60cc65fdda72cc3ad051636916f23e8c9c4c3046a01b23bdcc'],
];

const object = value => value !== null && typeof value === 'object' && !Array.isArray(value);
const iso = milliseconds => new Date(milliseconds).toISOString().replace('.000Z', 'Z');
const racePath = ({ season, round, grandPrixId }) =>
  `src/data/seasons/${season}/races/${String(round).padStart(2, '0')}-${grandPrixId}`;

function parseRelease(bytes, rule) {
  const release = JSON.parse(decoder.decode(bytes));
  if (!object(release) || typeof release.tag_name !== 'string' ||
      !/^v[0-9]{4}\.[0-9]{1,3}\.[0-9]{1,3}$/u.test(release.tag_name) ||
      release.html_url !== 'https://github.com/f1db/f1db/releases/tag/' + release.tag_name ||
      release.draft !== false || release.prerelease !== false ||
      typeof release.published_at !== 'string' || !/^\d{4}-\d{2}-\d{2}T\d{2}:\d{2}:\d{2}Z$/u.test(release.published_at)) {
    throw new Error('Invalid F1DB published release metadata.');
  }
  const published = Date.parse(release.published_at);
  if (!Number.isFinite(published) || iso(published) !== release.published_at) {
    throw new Error('Invalid F1DB release publication timestamp.');
  }
  if (Number(release.tag_name.slice(1, 5)) !== rule.season ||
      published < Date.parse(rule.localDayStarts) || published > Date.parse(rule.captureThrough)) return null;
  return release.tag_name;
}

function parseRef(bytes, releaseTag) {
  const ref = JSON.parse(decoder.decode(bytes));
  const target = ref?.object;
  if (ref?.ref !== 'refs/tags/' + releaseTag || !object(target) ||
      !['commit', 'tag'].includes(target.type) || typeof target.sha !== 'string' || !hashPattern.test(target.sha)) {
    throw new Error('F1DB tag reference does not resolve to a pinned Git object.');
  }
  return target;
}

function parseAnnotatedTag(bytes, releaseTag, sha) {
  const tag = JSON.parse(decoder.decode(bytes));
  if (tag?.tag !== releaseTag || tag.sha !== sha || tag.object?.type !== 'commit' ||
      typeof tag.object.sha !== 'string' || !hashPattern.test(tag.object.sha)) {
    throw new Error('F1DB annotated tag does not resolve to the expected Git commit.');
  }
  return tag.object.sha;
}

function addYamlField(line, current) {
  const field = /^([a-z][A-Za-z0-9]{0,63}):[ \t]*(.*)$/u.exec(line);
  if (!field || Object.hasOwn(current, field[1])) throw new Error('Invalid or repeated F1DB YAML field.');
  current[field[1]] = field[2];
}

// Only the scalar mappings and sequence layout F1DB uses for these files are accepted.
function yamlLines(bytes) {
  const text = decoder.decode(bytes).trimEnd();
  if (!text || /[\u0000-\u0008\u000b\u000c\u000e-\u001f\u007f]/u.test(text)) {
    throw new Error('Invalid F1DB YAML encoding.');
  }
  return text.split(/\r?\n/u);
}

function raceRecord(bytes) {
  const values = Object.create(null);
  for (const line of yamlLines(bytes)) addYamlField(line, values);
  return values;
}

function raceRows(bytes) {
  const rows = [];
  let current;
  for (const line of yamlLines(bytes)) {
    if (line.startsWith('- position:')) {
      current = Object.create(null);
      rows.push(current);
    } else if (!current || !/^  [a-z]/u.test(line)) {
      throw new Error('Unsupported F1DB classification row layout.');
    }
    addYamlField(line.slice(2), current);
  }
  if (rows.length > 32) throw new Error('F1DB classification exceeds the driver limit.');
  return rows;
}

function fieldRoster(rows) {
  const roster = new Map();
  for (const row of rows) {
    if (typeof row.driverId !== 'string' || typeof row.constructorId !== 'string' ||
        row.driverId.length > 64 || row.constructorId.length > 64 ||
        !slug.test(row.driverId) || !slug.test(row.constructorId) || roster.has(row.driverId)) {
      throw new Error('Invalid or repeated driver in the F1DB field.');
    }
    roster.set(row.driverId, row.constructorId);
  }
  return roster;
}

function fullWinner(race, grid, results) {
  const gridRows = raceRows(grid);
  const resultRows = raceRows(results);
  const starters = fieldRoster(gridRows);
  const finishers = fieldRoster(resultRows);
  if (starters.size < 20 || starters.size !== finishers.size ||
      [...starters].some(([driver, constructor]) => finishers.get(driver) !== constructor)) return null;

  const positions = new Set();
  let winner;
  for (const row of resultRows) {
    if (rank.test(row.position)) {
      const place = Number(row.position);
      if (place > starters.size || positions.has(place)) throw new Error('Ambiguous F1DB race classification.');
      positions.add(place);
      if (place === 1) winner = row;
    } else if (!classifications.has(row.position)) {
      throw new Error('Unknown F1DB race classification status.');
    }
  }
  if (!winner || !rank.test(race.laps) || winner.laps !== race.laps ||
      !/^("?)[0-9]{1,2}:[0-5][0-9]:[0-5][0-9]\.[0-9]{3}\1$/u.test(winner.time ?? '')) return null;
  return winner;
}

function captureBytes(bundle, field) {
  const value = bundle[field];
  if (typeof value !== 'string' || value.length === 0 || value.length % 4 !== 0 ||
      value.length > 4 * Math.ceil(limits[field] / 3) ||
      !/^[A-Za-z0-9+/]+={0,2}$/u.test(value)) {
    throw new Error('Invalid F1DB capture encoding.');
  }
  const binary = atob(value);
  if (binary.length > limits[field] || btoa(binary) !== value) throw new Error('Invalid F1DB capture size or encoding.');
  return Uint8Array.from(binary, char => char.charCodeAt(0));
}

function displaySlug(value) {
  return value.split('-').map(part => part[0].toUpperCase() + part.slice(1)).join(' ');
}

export function replayF1dbArchive(bytes, rule) {
  if (!(bytes instanceof Uint8Array) || bytes.byteLength === 0 || bytes.byteLength > archiveLimit) {
    throw new Error('F1DB evidence must contain a bounded, nonempty release capture.');
  }
  const bundle = JSON.parse(decoder.decode(bytes));
  if (!object(bundle) || bundle.format !== archiveFormat || !hashPattern.test(bundle.commit ?? '') ||
      Object.keys(bundle).length !== 8 || !Object.hasOwn(bundle, 'tag')) {
    throw new Error('Invalid F1DB release capture format.');
  }
  const releaseTag = parseRelease(captureBytes(bundle, 'release'), rule);
  if (releaseTag === null) return null;
  const ref = parseRef(captureBytes(bundle, 'ref'), releaseTag);
  const resolved = ref.type === 'tag' ? parseAnnotatedTag(captureBytes(bundle, 'tag'), releaseTag, ref.sha) : ref.sha;
  if (resolved !== bundle.commit || (ref.type === 'commit' && bundle.tag !== null)) {
    throw new Error('F1DB capture does not use the commit pinned by the published tag.');
  }

  const race = raceRecord(captureBytes(bundle, 'race'));
  if (race.id !== String(rule.raceId) || race.round !== String(rule.round) || race.date !== rule.date ||
      race.grandPrixId !== rule.grandPrixId || race.circuitId !== rule.circuitId ||
      (race.status !== undefined && race.status !== 'COMPLETED') ||
      (race.cancelled !== undefined && race.cancelled !== 'false')) return null;

  const winner = fullWinner(race, captureBytes(bundle, 'grid'), captureBytes(bundle, 'results'));
  if (!winner) return null;
  return {
    verdict: winner.constructorId === rule.predictedConstructor ? 'yes' : 'no',
    displayValue: `${displaySlug(winner.driverId)} won for ${labels[winner.constructorId] ?? displaySlug(winner.constructorId)}`,
  };
}

function createEvent([grandPrixId, country, circuitId, round, raceId, date, timezone, predictedConstructor,
  localDayStarts, resolvesAfter, scheduleSha256]) {
  const season = Number(date.slice(0, 4));
  const captureThrough = iso(Date.parse(resolvesAfter) + 7 * 86_400_000);
  const ruleData = Object.freeze({
    version: 'f1db-tagged-race-classification/v1',
    season, round, raceId, date, country, grandPrixId, circuitId, timezone,
    localDayStarts, captureThrough, predictedConstructor,
    scheduleCommit, scheduleSha256,
    scheduleSnapshotUrl: `${raw}/${scheduleCommit}/${racePath({ season, round, grandPrixId })}/race.yml`,
    sourceLicense: 'CC-BY-4.0',
    sourceLicenseUrl: 'https://creativecommons.org/licenses/by/4.0/',
    sourceAttribution: 'F1DB contributors',
    sourceArchive: 'Marked release, pinned Git commit, race record, starting grid and full race classification from F1DB',
  });
  return Object.freeze({
    id: `f1-${grandPrixId}-${date}`,
    category: 'Sports',
    leagueKey: 'formula-1',
    leagueLabel: 'Formula 1',
    question: `Will a ${labels[predictedConstructor]} driver win the ${country} Grand Prix on ${date}?`,
    sourceLabel: 'F1DB community dataset · CC BY 4.0',
    sourceUrl,
    closesAt: iso(Date.parse(localDayStarts) - 1_800_000),
    resolvesAfter,
    captureThrough,
    rule: `Yes if the exact Grand Prix race classification lists a ${labels[predictedConstructor]} driver in first place. Another constructor winning gives No. Use the complete F1DB race and grid records from one published edition for ${date}. A moved or cancelled race, incomplete classification or unavailable edition stays unresolved.`,
    ruleData,
    replay: bytes => replayF1dbArchive(bytes, ruleData),
  });
}

export const formulaOneEvents = Object.freeze(specs.map(createEvent));

async function readSource(url, limit, fetcher) {
  if (typeof url !== 'string' || (!url.startsWith(api + '/') && !url.startsWith(raw + '/'))) {
    throw new Error('F1DB capture URL falls outside the fixed repository.');
  }
  const response = await fetcher(url, {
    redirect: 'error',
    credentials: 'omit',
    signal: AbortSignal.timeout(6000),
    headers: { Accept: url.startsWith(api + '/') ? 'application/vnd.github+json' : 'text/plain' },
  });
  if (response.redirected || (response.url && response.url !== url)) throw new Error('Unexpected F1DB source location.');
  if (response.status === 404) return null;
  if (!response.ok || !response.body || Number(response.headers.get('content-length')) > limit) {
    throw new Error('F1DB capture is unavailable or exceeds its limit.');
  }
  const reader = response.body.getReader();
  const buffer = new Uint8Array(limit);
  let length = 0;
  try {
    for (;;) {
      const { done, value } = await reader.read();
      if (done) return buffer.subarray(0, length);
      if (length + value.byteLength > limit) {
        await reader.cancel();
        throw new Error('F1DB capture exceeded its stream limit.');
      }
      buffer.set(value, length);
      length += value.byteLength;
    }
  } finally {
    reader.releaseLock();
  }
}

function encodeBytes(bytes) {
  let value = '';
  for (const byte of bytes) value += String.fromCharCode(byte);
  return btoa(value);
}

export async function captureF1dbEvidence(event, fetcher = fetch) {
  if (!formulaOneEvents.includes(event)) throw new Error('Expected a canonical F1DB event.');
  const rule = event.ruleData;
  const release = await readSource(sourceUrl, limits.release, fetcher);
  if (!release) return null;
  const releaseTag = parseRelease(release, rule);
  if (releaseTag === null) return null;

  const refBytes = await readSource(api + '/git/ref/tags/' + releaseTag, limits.ref, fetcher);
  if (!refBytes) return null;
  const ref = parseRef(refBytes, releaseTag);
  const tag = ref.type === 'tag' ? await readSource(api + '/git/tags/' + ref.sha, limits.tag, fetcher) : null;
  if (ref.type === 'tag' && !tag) return null;
  const commit = tag ? parseAnnotatedTag(tag, releaseTag, ref.sha) : ref.sha;
  const location = `${raw}/${commit}/${racePath(rule)}/`;
  const [race, grid, results] = await Promise.all([
    readSource(location + 'race.yml', limits.race, fetcher),
    readSource(location + 'starting-grid-positions.yml', limits.grid, fetcher),
    readSource(location + 'race-results.yml', limits.results, fetcher),
  ]);
  if (!race || !grid || !results) return null;

  const bytes = encoder.encode(JSON.stringify({
    format: archiveFormat, commit, release: encodeBytes(release), ref: encodeBytes(refBytes),
    tag: tag && encodeBytes(tag), race: encodeBytes(race), grid: encodeBytes(grid), results: encodeBytes(results),
  }));
  return event.replay(bytes) ? bytes : null;
}
