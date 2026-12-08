import { pathToFileURL } from 'node:url';
import {
  cpiPickArchiveLimit, cpiPickRule, createCpiPickManifest, replayCpiPick, validateCpiPickCaptureTime,
} from './aura-cpi-pick.mjs';
import { createPickCapture, runPickCaptureCli } from './capture-headline-pick.mjs';

const actions = createPickCapture({
  label: 'BLS CPI', sourceUrl: cpiPickRule.sourceUrl, archiveLimit: cpiPickArchiveLimit,
  validateCaptureTime: validateCpiPickCaptureTime, createManifest: createCpiPickManifest, replay: replayCpiPick,
});
export const { capture: captureCpiPick, saveCapture: saveCpiPickCapture, replaySaved: replaySavedCpiPick } = actions;

if (process.argv[1] && pathToFileURL(process.argv[1]).href === import.meta.url) {
  await runPickCaptureCli(process.argv.slice(2), actions, 'pilot/capture-aura-cpi-pick.mjs');
}
