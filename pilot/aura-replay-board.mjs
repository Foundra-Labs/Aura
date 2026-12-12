import { historicalOracleExamples } from './aura-historical-oracles.mjs';
import { treasuryOracleExamples } from './aura-treasury-oracles.mjs';
import { earthquakeOracleExample } from './aura-usgs-archive.mjs';

const examples = [...historicalOracleExamples, earthquakeOracleExample, ...treasuryOracleExamples];

function element(tag, text, className) {
  const node = document.createElement(tag);
  if (text) node.textContent = text;
  if (className) node.className = className;
  return node;
}

function button(text, className) {
  const action = element('button', text, className);
  action.type = 'button';
  return action;
}

function renderReplayCard(example) {
  const card = element('article', '', 'panel headline-pick replay-card');
  card.id = example.id;
  const title = element('h3', example.title);
  title.id = `${example.id}-title`;
  card.setAttribute('aria-labelledby', title.id);
  const date = element('p', example.observation, 'headline-deadline');
  const action = button('Replay outcome', 'button primary');
  const status = element('p', '', 'inline-message');
  status.setAttribute('role', 'status');
  status.hidden = true;
  const source = element('a', 'Original record', 'headline-source-link');
  source.href = example.sourceUrl;
  source.target = '_blank';
  source.rel = 'noopener noreferrer';
  const capture = element('a', 'Download capture', 'headline-source-link');
  capture.href = example.capturePath;
  capture.download = '';

  let pick;
  let verified;
  const picks = element('div', '', 'headline-options');
  picks.setAttribute('role', 'group');
  picks.setAttribute('aria-label', 'Make a practice pick');
  const choices = ['yes', 'no'].map(answer => {
    const option = button(answer === 'yes' ? 'Yes' : 'No', 'button quiet');
    option.setAttribute('aria-pressed', 'false');
    option.addEventListener('click', () => {
      pick = answer;
      for (const choice of choices) choice.setAttribute('aria-pressed', String(choice === option));
      updateResult();
    });
    return option;
  });
  picks.append(...choices);

  function updateResult() {
    if (!verified) return;
    const result = verified.verdict === 'yes' ? 'Yes' : 'No';
    const guess = pick ? (pick === verified.verdict ? ' · Your pick matched' : ' · Your pick differed') : '';
    status.textContent = `${result} · ${verified.displayValue}${guess}`;
  }

  action.addEventListener('click', async () => {
    action.disabled = true;
    verified = undefined;
    status.hidden = false;
    status.classList.remove('error');
    status.textContent = 'Checking the archived capture…';
    try {
      const response = await fetch(example.capturePath, {
        credentials: 'omit', redirect: 'error', signal: AbortSignal.timeout(8000),
      });
      if (!response.ok) throw new Error('Capture unavailable');
      const result = await example.replay(new Uint8Array(await response.arrayBuffer()));
      if (result.sha256 !== example.sha256 || !['yes', 'no'].includes(result.verdict)) {
        throw new Error('Capture or verdict mismatch');
      }
      verified = result;
      updateResult();
    } catch {
      status.classList.add('error');
      status.textContent = 'The capture could not be verified. Try again or open the original record.';
    } finally {
      action.disabled = false;
    }
  });

  const controls = element('div', '', 'headline-actions');
  controls.append(action, source, capture);
  if (example.id === 'sandy-battery-water-level') {
    const receipt = element('a', 'Open evidence receipt', 'headline-source-link');
    receipt.href = '/receipts/';
    controls.append(receipt);
  }
  const evidence = element('details', '', 'sources official-release-digest');
  const hash = element('p');
  hash.append('Capture SHA-256 ', element('code', example.sha256));
  evidence.append(element('summary', 'Decision rule and evidence'), element('p', example.rule),
    element('p', example.sourceLabel, 'muted'), hash);
  card.append(element('p', example.category, 'headline-category'), title, date, picks, controls, status, evidence);
  return card;
}

document.getElementById('replay-demo-cards').replaceChildren(...examples.map(renderReplayCard));

const copyReplay = document.getElementById('copy-noaa-replay');
if (copyReplay) {
  const command = document.getElementById('noaa-replay-command');
  const status = document.getElementById('noaa-replay-status');
  copyReplay.hidden = false;
  copyReplay.addEventListener('click', async () => {
    try {
      await navigator.clipboard.writeText(command.textContent);
      status.textContent = 'Replay command copied.';
    } catch {
      const selection = window.getSelection();
      const range = document.createRange();
      range.selectNodeContents(command);
      selection?.removeAllRanges();
      selection?.addRange(range);
      status.textContent = 'Select and copy the replay command above.';
    }
    status.hidden = false;
  });
}
