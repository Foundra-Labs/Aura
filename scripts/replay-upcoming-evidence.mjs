import { readFile } from 'node:fs/promises';
import { replayUpcomingEvidence } from '../pilot/aura-upcoming-evidence.mjs';
import { upcomingEvents } from '../pilot/aura-upcoming-events.mjs';

try {
  const [path, ...extra] = process.argv.slice(2);
  if (!path || extra.length) throw new Error('Usage: node scripts/replay-upcoming-evidence.mjs <evidence.json>');
  const archive = JSON.parse(await readFile(path, 'utf8'));
  const event = upcomingEvents.find(item => item.id === archive?.terms?.id);
  if (!event) throw new Error('This checkout does not contain the locked event.');
  console.log(JSON.stringify(await replayUpcomingEvidence(event, archive), null, 2));
} catch (error) {
  console.error(error.message);
  process.exitCode = 1;
}
