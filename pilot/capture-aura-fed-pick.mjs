import { pathToFileURL } from 'node:url';
import {
  createFedPickManifest, fedPickArchiveLimit, fedPickRule, replayFedPick, validateFedPickCaptureTime,
} from './aura-fed-pick.mjs';
import { createPickCapture, runPickCaptureCli } from './capture-headline-pick.mjs';

const actions = createPickCapture({
  label: 'Federal Reserve', sourceUrl: fedPickRule.sourceUrl, archiveLimit: fedPickArchiveLimit,
  validateCaptureTime: validateFedPickCaptureTime, createManifest: createFedPickManifest, replay: replayFedPick,
});
export const { saveCapture: saveFedPickCapture, replaySaved: replaySavedFedPick } = actions;

if (process.argv[1] && pathToFileURL(process.argv[1]).href === import.meta.url) {
  await runPickCaptureCli(process.argv.slice(2), actions, 'pilot/capture-aura-fed-pick.mjs');
}
