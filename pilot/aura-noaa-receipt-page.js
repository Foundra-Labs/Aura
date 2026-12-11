import { historicalNoaaReceiptId, noaaReceiptLimit, noaaReceiptPath, verifyNoaaReceipt } from '/markets/aura-noaa-receipt.mjs';
import { readUpcomingBytes } from '/markets/aura-upcoming-evidence.mjs';

const element = id => document.getElementById('receipt-' + id);
const production = 'https://markets.foundraaura.com';
const date = new Intl.DateTimeFormat(undefined, { dateStyle: 'medium', timeStyle: 'long', timeZone: 'UTC' });
const status404 = {
  pending: 'Pending. Evidence collection has not started for this pick.',
  awaiting_capture: 'Pending. A verified capture has not been published yet.',
  unresolved: 'Unresolved. No usable evidence was captured during the collection window.',
};
let latestLoad = 0;
let downloadUrl;

function readLink() {
  const page = new URL(location.href);
  const requested = page.searchParams.get('event') ?? historicalNoaaReceiptId;
  const path = noaaReceiptPath(requested);
  const fingerprint = /^#sha256=([a-f0-9]{64})$/i.exec(page.hash)?.[1].toLowerCase();
  if (!path || (page.hash && !fingerprint) || page.searchParams.size > 1 ||
      [...page.searchParams.keys()].some(key => key !== 'event')) return null;
  return { requested, path, fingerprint };
}

function clearResult() {
  for (const id of ['result', 'cli', 'link-field', 'observation', 'close-row', 'capture-row']) {
    element(id).hidden = true;
  }
  element('copy-status').textContent = '';
  if (downloadUrl) {
    URL.revokeObjectURL(downloadUrl);
    element('download').removeAttribute('href');
    downloadUrl = undefined;
  }
}

function notice(message, { error = false, retry = false } = {}) {
  const status = element('status');
  status.textContent = message;
  status.classList.toggle('error', error);
  element('retry').hidden = !retry;
}

function showTime(id, value) {
  if (!value) return;
  const time = element(id);
  time.dateTime = value;
  time.textContent = date.format(new Date(value));
  element(id + '-row').hidden = false;
}

function render(result, bytes, { path, fingerprint }) {
  element('title').textContent = result.title;
  element('observation').textContent = result.observation ?? '';
  element('observation').hidden = !result.observation;
  element('verdict').textContent = `${result.verdict === 'yes' ? 'Yes' : 'No'} · ${result.displayValue}`;
  element('rule').textContent = result.rule;
  element('commitment').textContent = result.kind === 'historical'
    ? 'Aura pinned this replay rule after the event.'
    : 'The replay rule matches the terms registered for this forward pick.';
  const source = element('source');
  source.href = result.sourceUrl;
  source.textContent = `Original record · ${result.sourceLabel}`;
  showTime('close', result.closesAt);
  showTime('capture', result.capturedAt);
  element('terms-hash').textContent = result.termsSha256;
  element('evidence-hash').textContent = result.evidenceSha256;
  element('file-hash').textContent = result.receiptSha256;

  const download = element('download');
  downloadUrl = URL.createObjectURL(new Blob([bytes], { type: 'application/json' }));
  download.href = downloadUrl;
  download.download = result.id + '.json';

  const share = new URL('/receipts/', location.origin);
  share.searchParams.set('event', result.id);
  share.hash = 'sha256=' + result.receiptSha256;
  element('link').value = share.href;
  const archive = new URL(path, production);
  archive.hash = share.hash;
  element('command').textContent = `curl -fsS ${production}/receipts/verify.mjs -o aura-verify.mjs && node aura-verify.mjs '${archive.href}'`;

  element('result').hidden = false;
  element('cli').hidden = false;
  notice(fingerprint
    ? 'Verified. The file matches the shared fingerprint and the archived outcome replayed successfully.'
    : 'Verified. Copy the receipt link to pin the exact file fingerprint.');
}

async function load() {
  const revision = ++latestLoad;
  clearResult();
  const link = readLink();
  if (!link) {
    notice('This receipt link has an unsupported event or fingerprint. Open a receipt link from Aura.', { error: true });
    return;
  }
  const { requested, path, fingerprint } = link;
  notice('Checking the archived receipt…');
  try {
    const response = await fetch(path, {
      credentials: 'omit', redirect: 'error', signal: AbortSignal.timeout(10_000),
    });
    if (response.status === 404) {
      const payload = JSON.parse(new TextDecoder().decode(await readUpcomingBytes(response, 4096)));
      if (revision !== latestLoad) return;
      if (Object.hasOwn(status404, payload?.status)) {
        notice(status404[payload.status], { retry: payload.status !== 'unresolved' });
        return;
      }
    }
    if (!response.ok) throw new Error('Archive unavailable');
    const bytes = await readUpcomingBytes(response, noaaReceiptLimit);
    const result = await verifyNoaaReceipt(bytes, { expectedSha256: fingerprint });
    if (revision !== latestLoad) return;
    if (result.id !== requested) throw new Error('Wrong archive');
    render(result, bytes, link);
  } catch {
    if (revision !== latestLoad) return;
    notice(fingerprint
      ? 'Could not verify the pinned receipt. The file is unavailable or does not match this fingerprint.'
      : 'Could not verify the receipt. The archive is unavailable or failed replay.', { error: true, retry: true });
  }
}

async function copy(text, success, fallback) {
  const status = element('copy-status');
  try {
    await navigator.clipboard.writeText(text);
    status.textContent = success;
  } catch {
    fallback();
    status.textContent = 'Copy the selected text.';
  }
}

element('retry').addEventListener('click', () => {
  element('status').focus({ preventScroll: true });
  void load();
});
element('copy-link').addEventListener('click', () => {
  const link = element('link');
  void copy(link.value, 'Receipt link copied.', () => {
    element('link-field').hidden = false;
    link.focus();
    link.select();
  });
});
element('copy-command').addEventListener('click', () => {
  const command = element('command');
  void copy(command.textContent, 'Verification command copied.', () => {
    const range = new Range();
    range.selectNodeContents(command);
    const selection = window.getSelection();
    selection.removeAllRanges();
    selection.addRange(range);
  });
});
document.querySelector('.skip-link').addEventListener('click', event => {
  event.preventDefault();
  document.getElementById('main-content').focus();
});
window.addEventListener('hashchange', load);
void load();
