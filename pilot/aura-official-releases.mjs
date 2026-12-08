import { blsCpiExample, replayBlsCpiExample } from './official-bls-cpi.mjs';
import { nyFedSofrExample, replayNyFedSofrExample } from './official-nyfed-sofr.mjs';

const examples = [[blsCpiExample, replayBlsCpiExample], [nyFedSofrExample, replayNyFedSofrExample]];
const nyFedReferenceRateNotice = 'The Secured Overnight Financing Rate (SOFR) data is subject to the Terms of Use posted at newyorkfed.org. The New York Fed is not responsible for publication of the Secured Overnight Financing Rate (SOFR) data by Foundra Labs LLC, does not sanction or endorse any particular republication, and has no liability for your use.';
const nyFedAffiliationNotice = 'Foundra Labs LLC is not affiliated with the New York Fed. The New York Fed does not sanction, endorse, or recommend any products or services offered by Foundra Labs LLC.';

function element(tag, text, className) {
  const node = document.createElement(tag);
  node.textContent = text;
  if (className) node.className = className;
  return node;
}

function recordCard(example, replay) {
  const card = element('article', '', 'venue-card official-release-card');
  const publisher = element('p', example.publisher, 'muted');
  const title = element('h3', example.title);
  title.id = `${example.id}-title`;
  card.setAttribute('aria-labelledby', title.id);
  const controls = element('div', '', 'controls');
  const verify = element('button', 'Replay record', 'button quiet');
  verify.type = 'button';
  const original = element('a', 'Official record', 'button quiet');
  original.href = example.sourceUrl;
  original.target = '_blank';
  original.rel = 'noopener noreferrer';
  const capture = element('a', 'Download capture', 'button quiet');
  capture.href = example.fixturePath;
  capture.download = '';
  const notices = element('a', 'Source and asset notices', 'button quiet');
  notices.href = '/markets/sources/THIRD-PARTY-NOTICES.txt';
  const status = element('p', '', 'inline-message');
  status.setAttribute('role', 'status');
  status.hidden = true;
  const fingerprint = element('details', '', 'sources official-release-digest');
  const hash = element('code', '');
  if (example.downloadSha256) {
    const archive = element('p', 'Uncompressed HTML SHA-256 ');
    const download = element('p', 'Downloaded gzip SHA-256 ');
    archive.append(hash);
    download.append(element('code', example.downloadSha256));
    fingerprint.append(element('summary', 'Archive and download hashes'), archive, download);
  } else {
    fingerprint.append(element('summary', 'Capture SHA-256'), hash);
  }
  fingerprint.hidden = true;

  verify.addEventListener('click', async () => {
    verify.disabled = true;
    status.hidden = false;
    status.classList.remove('error');
    status.textContent = 'Checking the archived record…';
    fingerprint.hidden = true;
    try {
      const response = await fetch(example.fixturePath, {
        credentials: 'omit', redirect: 'error', signal: AbortSignal.timeout(8000),
      });
      if (!response.ok) throw new Error('Archive unavailable');
      const result = await replay(new Uint8Array(await response.arrayBuffer()));
      status.textContent = `Archived result reproduced · ${result.displayValue}`;
      hash.textContent = result.sha256;
      fingerprint.hidden = false;
    } catch {
      status.classList.add('error');
      status.textContent = 'The archived record could not be verified. Try again or open the official record.';
    } finally {
      verify.disabled = false;
    }
  });

  controls.append(verify, original, capture, notices);
  card.append(publisher, title, controls, status, fingerprint);
  if (example.sourceId === nyFedSofrExample.sourceId) {
    const terms = element('a', 'New York Fed Terms of Use');
    terms.href = 'https://www.newyorkfed.org/privacy/termsofuse';
    card.append(element('p', nyFedReferenceRateNotice, 'muted'),
      element('p', nyFedAffiliationNotice, 'muted'), terms);
  }
  return card;
}

document.getElementById('official-release-records').replaceChildren(...examples.map(([example, replay]) => recordCard(example, replay)));
