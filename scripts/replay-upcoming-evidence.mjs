import { createReadStream } from 'node:fs';
import { Readable } from 'node:stream';
import { readUpcomingArchive, readUpcomingBytes, replayUpcomingEvidence,
  upcomingArchiveLimit } from '../pilot/aura-upcoming-evidence.mjs';
import { findUpcomingEvent } from '../pilot/aura-upcoming-events.mjs';

try {
  const [path, ...extra] = process.argv.slice(2);
  if (!path || extra.length) throw new Error('Usage: node scripts/replay-upcoming-evidence.mjs <evidence.json>');
  const body = Readable.toWeb(createReadStream(path));
  const archive = readUpcomingArchive(await readUpcomingBytes(new Response(body), upcomingArchiveLimit));
  const event = findUpcomingEvent(archive?.terms?.id);
  if (!event) throw new Error('This checkout does not contain the locked event.');
  console.log(JSON.stringify(await replayUpcomingEvidence(event, archive), null, 2));
} catch (error) {
  console.error(error.message);
  process.exitCode = 1;
}
