// These replays operate on same-origin fixture bytes. They do not contact either
// publisher. The pinned digest binds the parser to a captured HTTPS response,
// which is a record of what the catalog reported, without a publisher signature.
const fireball = {
  id: 'chelyabinsk-impact-energy',
  category: 'Space',
  title: 'Chelyabinsk fireball · estimated impact energy',
  sourceLabel: 'NASA/JPL CNEOS Fireball Data API',
  sourceUrl: 'https://ssd-api.jpl.nasa.gov/fireball.api?date-min=2013-02-15&date-max=2013-02-16&energy-min=100',
  capturePath: '/markets/replay/nasa-chelyabinsk-fireball.json',
  sha256: 'c6df71b50b86cfae178c39ada721e1c04180c372340a2c16656ceb0f48ce68cf',
  observation: 'February 15, 2013, 03:20:26 UTC · catalog API v1.2',
  rule: 'Yes if the catalog’s estimated impact energy is at least 400 kilotons of TNT equivalent.',
};

const waterLevel = {
  id: 'sandy-battery-water-level',
  category: 'Weather',
  title: 'Hurricane Sandy · water level at The Battery',
  sourceLabel: 'NOAA Center for Operational Oceanographic Products and Services',
  sourceUrl: 'https://api.tidesandcurrents.noaa.gov/api/prod/datagetter?product=water_level&application=foundra_aura_archive&begin_date=20121030+01%3A00&end_date=20121030+01%3A54&datum=MLLW&station=8518750&time_zone=gmt&units=metric&format=json',
  capturePath: '/markets/replay/noaa-sandy-battery-water-level.json',
  sha256: 'e0803d9a35d56954b648c02ea4056c8c8a1f1407e1e3164e5e71715a998ab27d',
  observation: 'October 30, 2012, 01:00–01:54 UTC · NOAA station 8518750 · verified readings',
  rule: 'Yes if the highest verified six-minute water level in the window is at least 4.284 m above Mean Lower Low Water.',
};

const fireballFields = ['date', 'energy', 'impact-e', 'lat', 'lat-dir', 'lon', 'lon-dir', 'alt', 'vel'];
const waterLevelMinutes = ['00', '06', '12', '18', '24', '30', '36', '42', '48', '54'];

async function checkedCapture(bytes, byteCount, expectedSha256) {
  if (!(bytes instanceof Uint8Array) || bytes.byteLength !== byteCount) {
    throw new Error('The capture byte length differs from the pinned record.');
  }
  const capture = Uint8Array.from(bytes);
  const digest = new Uint8Array(await globalThis.crypto.subtle.digest('SHA-256', capture));
  const sha256 = Array.from(digest, byte => byte.toString(16).padStart(2, '0')).join('');
  if (sha256 !== expectedSha256) throw new Error('The capture SHA-256 differs from the pinned record.');
  return { sha256, record: JSON.parse(new TextDecoder('utf-8', { fatal: true }).decode(capture)) };
}

function thousandths(value) {
  const parts = typeof value === 'string' && /^(-?)([0-9]{1,6})(?:\.([0-9]{1,3}))?$/.exec(value);
  if (!parts) throw new Error('The capture has an invalid decimal reading.');
  const unsigned = BigInt(parts[2] + (parts[3] ?? '').padEnd(3, '0'));
  return parts[1] === '-' ? -unsigned : unsigned;
}

async function replayFireball(bytes) {
  const { sha256, record } = await checkedCapture(bytes, 247, fireball.sha256);
  if (record?.signature?.source !== 'NASA/JPL Fireball Data API' || record.signature.version !== '1.2' ||
      record.count !== '1' || !Array.isArray(record.fields) ||
      record.fields.length !== fireballFields.length ||
      !fireballFields.every((field, index) => record.fields[index] === field) ||
      !Array.isArray(record.data) || record.data.length !== 1 || !Array.isArray(record.data[0])) {
    throw new Error('The capture does not match the locked NASA/JPL catalog edition.');
  }
  const row = record.data[0];
  if (row.length !== fireballFields.length || row[0] !== '2013-02-15 03:20:26' ||
      row[3] !== '54.8' || row[4] !== 'N' || row[5] !== '61.1' || row[6] !== 'E') {
    throw new Error('The capture does not match the locked Chelyabinsk event.');
  }
  const estimatedImpactEnergy = row[2];
  const reading = thousandths(estimatedImpactEnergy);
  if (reading < 0n) throw new Error('The estimated impact energy cannot be negative.');
  return {
    sha256,
    displayValue: `${estimatedImpactEnergy} kt TNT equivalent (estimated)`,
    verdict: reading >= 400_000n ? 'yes' : 'no',
  };
}

async function replayWaterLevel(bytes) {
  const { sha256, record } = await checkedCapture(bytes, 845, waterLevel.sha256);
  // The response identifies the station. Units, datum and time basis are bound
  // by the exact publisher request URL paired with the fixture pin above.
  if (record?.metadata?.id !== '8518750' || record.metadata.name !== 'The Battery' ||
      !Array.isArray(record.data) || record.data.length !== waterLevelMinutes.length) {
    throw new Error('The capture does not match the locked NOAA gauge and observation window.');
  }

  let peak;
  for (const [index, reading] of record.data.entries()) {
    if (reading?.t !== `2012-10-30 01:${waterLevelMinutes[index]}` || reading.q !== 'v' ||
        reading.f !== '0,0,0,0') {
      throw new Error('The NOAA capture has an incomplete or unverified reading.');
    }
    const millimeters = thousandths(reading.v);
    if (!peak || millimeters > peak.millimeters) {
      peak = { millimeters, value: reading.v, time: reading.t.slice(-5) };
    }
  }

  return {
    sha256,
    displayValue: `${peak.value} m above MLLW at ${peak.time} UTC`,
    verdict: peak.millimeters >= 4284n ? 'yes' : 'no',
  };
}

export const historicalOracleExamples = [
  { ...fireball, replay: replayFireball },
  { ...waterLevel, replay: replayWaterLevel },
];
