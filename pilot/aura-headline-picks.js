import { cpiPickArchiveLimit, cpiPickRule, replayCpiPick } from './aura-cpi-pick.mjs';
import { fedPickArchiveLimit, fedPickRule, replayFedPick } from './aura-fed-pick.mjs';
import { replayUpcomingEvidence, upcomingTermsSha256 } from './aura-upcoming-evidence.mjs';
import { findUpcomingEvent, upcomingPickEvents } from './aura-upcoming-events.mjs';
import { stateWeatherCities } from './aura-state-weather-cities.mjs';

async function scheduledHeadlines() {
  const now = Date.now();
  const first = (Math.floor(now / 86_400_000) * 6) % stateWeatherCities.length;
  const featured = new Set([...stateWeatherCities, ...stateWeatherCities].slice(first, first + 6).map(city => city.state));
  const scheduled = upcomingPickEvents(now).filter(event => {
    const state = event.ruleData.state;
    return !state || weatherView.value === 'all' || weatherView.value === state ||
      (weatherView.value === 'featured' && featured.has(state));
  });
  const sharedEvent = findUpcomingEvent(openedId);
  if (sharedEvent && !scheduled.some(event => event.id === sharedEvent.id)) scheduled.push(sharedEvent);
  return Promise.all(scheduled.map(async event => ({
    ...event, source: event.sourceLabel, event, termsSha256: await upcomingTermsSha256(event),
  })));
}
const headlines = [
  {
    id: fedPickRule.id, category: 'Markets', question: 'Will the Fed’s rate ceiling fall below 4%?',
    closesAt: fedPickRule.closesAt, source: 'Federal Reserve',
    sourceUrl: 'https://www.federalreserve.gov/monetarypolicy/fomccalendars.htm',
    rule: 'Use the December 9 FOMC statement. Yes if the upper end of the federal funds target range is below 4.00%. No at 4.00% or higher. The capture window ends at 21:30 UTC on release day.',
    replay: { label: 'Fed', publisher: 'Federal Reserve', rule: fedPickRule, archiveLimit: fedPickArchiveLimit, verify: replayFedPick },
  },
  {
    id: cpiPickRule.id, category: 'Markets', question: 'Will U.S. inflation come in at 3% or higher?',
    closesAt: cpiPickRule.closesAt, source: 'Bureau of Labor Statistics',
    sourceUrl: 'https://www.bls.gov/schedule/news_release/cpi.htm',
    rule: 'Use the dated December 10 BLS archive for November 2026 CPI. Yes at 3.0% or higher in Table 1, CPI-U, U.S. city average, all items, unadjusted 12-month change. No below 3.0%. The capture window ends at 16:00 UTC on release day.',
    replay: { label: 'CPI', publisher: 'BLS', rule: cpiPickRule, archiveLimit: cpiPickArchiveLimit, verify: replayCpiPick },
  },
];

const sideLabels = { yes: 'Yes', no: 'No' };
const storagePrefix = 'foundra-aura-headline-pick-v1:';

function getSavedPick(id) {
  try {
    const saved = localStorage.getItem(storagePrefix + id);
    return saved === 'yes' || saved === 'no' ? saved : null;
  } catch { return null; }
}

async function communityTopic(input) {
  const question = typeof input?.question === 'string' ? input.question.trim() : '';
  const rule = typeof input?.rule === 'string' ? input.rule.trim() : '';
  if (question.length < 10 || question.length > 160 || !rule || rule.length > 350) {
    throw new Error('Enter a question and the exact condition for Yes or No.');
  }
  const source = typeof input.sourceUrl === 'string' && input.sourceUrl.length <= 250 ? URL.parse(input.sourceUrl) : null;
  if (!source || source.protocol !== 'https:' || source.username || source.password || source.href.length > 250) {
    throw new Error('Use a public HTTPS link for the decision source.');
  }
  const closes = Date.parse(input.closesAt);
  if (!Number.isFinite(closes) || new Date(closes).toISOString() !== input.closesAt) {
    throw new Error('Choose a valid closing time.');
  }
  const data = { question, rule, sourceUrl: source.href, closesAt: input.closesAt };
  const topic = JSON.stringify(data);
  const digest = await crypto.subtle.digest('SHA-256', new TextEncoder().encode(topic));
  const id = 'community-' + Array.from(new Uint8Array(digest), byte => byte.toString(16).padStart(2, '0')).join('');
  return { ...data, id, topic, category: 'Community', source: source.hostname };
}

function element(tag, text, className) {
  const node = document.createElement(tag);
  node.textContent = text;
  if (className) node.className = className;
  return node;
}

const board = document.getElementById('headline-picks');
const status = document.getElementById('pick-share-status');
const copyField = document.getElementById('pick-share-link');
const url = new URL(window.location.href);
const openedId = url.searchParams.get('pick');
const weatherView = document.getElementById('weather-state');
for (const { state, stateName, city } of stateWeatherCities) {
  const option = element('option', `${stateName} · ${city}`);
  option.value = state;
  weatherView.append(option);
}
const requestedView = url.searchParams.get('state');
if ([...weatherView.options].some(option => option.value === requestedView)) weatherView.value = requestedView;
const incomingSide = url.searchParams.get('side');
const sharedSide = incomingSide === 'yes' || incomingSide === 'no' ? incomingSide : null;
const dateFormat = new Intl.DateTimeFormat(undefined,
  { month: 'short', day: 'numeric', hour: 'numeric', minute: '2-digit', timeZoneName: 'short' });

function pickLink(headline, side) {
  const link = new URL('/markets/', url.origin);
  link.searchParams.set('pick', headline.id);
  if (side) link.searchParams.set('side', side);
  if (headline.topic) link.searchParams.set('topic', headline.topic);
  if (headline.termsSha256) link.searchParams.set('terms', headline.termsSha256);
  link.hash = 'picks';
  return link;
}

function upcomingReplayControls(event, termsHash) {
  const section = element('div', '', 'headline-evidence-replay');
  const terms = element('p', 'Locked rule SHA-256 ');
  terms.classList.add('official-release-digest');
  terms.append(element('code', termsHash));
  section.append(terms);
  section.append(element('p', `Evidence collection begins ${dateFormat.format(new Date(event.resolvesAfter))}.`));
  const actions = element('div', '', 'headline-actions');
  const check = element('button', 'Replay outcome', 'button quiet');
  check.type = 'button';
  const endpoint = '/api/aura-upcoming-evidence?' + new URLSearchParams({ id: event.id });
  const download = element('a', 'Download replay evidence', 'headline-source-link');
  download.download = `${event.id}.json`;
  download.hidden = true;
  actions.append(check, download);
  const message = element('p', '', 'official-release-digest');
  message.setAttribute('role', 'status');
  section.append(actions, message);
  let checking = false;
  let downloadUrl;
  function update() {
    check.disabled = checking || Date.now() < Date.parse(event.resolvesAfter);
  }
  check.addEventListener('click', async () => {
    if (check.disabled) return;
    checking = true;
    update();
    download.hidden = true;
    if (downloadUrl) {
      URL.revokeObjectURL(downloadUrl);
      downloadUrl = undefined;
      download.removeAttribute('href');
    }
    message.textContent = 'Checking the archived evidence…';
    try {
      const response = await fetch(endpoint, { credentials: 'omit', signal: AbortSignal.timeout(10_000) });
      const bytes = await response.arrayBuffer();
      const archive = JSON.parse(new TextDecoder('utf-8', { fatal: true }).decode(bytes));
      if (response.status === 404 && ['pending', 'awaiting_capture', 'unresolved'].includes(archive.status)) {
        message.textContent = archive.status === 'unresolved'
          ? 'Unresolved. No usable record was captured within the collection window.'
          : 'The verified capture is not available yet. Try again later.';
        return;
      }
      if (!response.ok) throw new Error('Archive unavailable');
      const result = await replayUpcomingEvidence(event, archive);
      message.textContent = `${sideLabels[result.verdict]} · ${result.displayValue}. Capture SHA-256 ${result.evidenceSha256}`;
      downloadUrl = URL.createObjectURL(new Blob([bytes], { type: 'application/json' }));
      download.href = downloadUrl;
      download.hidden = false;
    } catch {
      message.textContent = 'The archived outcome could not be verified. Try again or check the source.';
    } finally {
      checking = false;
      update();
    }
  });
  update();
  return { section, update };
}

function evidenceReplayForm({ label, publisher, rule, archiveLimit, verify }) {
  const form = element('form', '', 'headline-evidence-replay');
  const html = element('input');
  html.type = 'file';
  html.accept = '.html,.htm,text/html';
  html.required = true;
  const manifest = element('input');
  manifest.type = 'file';
  manifest.accept = '.json,application/json';
  manifest.required = true;
  const htmlLabel = element('label', `Saved ${publisher} release HTML`);
  const manifestLabel = element('label', 'Capture manifest JSON');
  htmlLabel.append(html);
  manifestLabel.append(manifest);
  const submit = element('button', `Replay ${label} outcome`, 'button quiet');
  submit.type = 'submit';
  const result = element('p');
  result.setAttribute('role', 'status');
  form.append(htmlLabel, manifestLabel, submit, result);
  form.addEventListener('change', () => { result.textContent = ''; });
  form.addEventListener('submit', async event => {
    event.preventDefault();
    if (Date.now() < Date.parse(rule.scheduledAt)) {
      result.textContent = `Replay opens after the scheduled ${publisher} release.`;
      return;
    }
    const archive = html.files?.[0];
    const ruleManifest = manifest.files?.[0];
    if (!archive || !ruleManifest) return;
    if (archive.size > archiveLimit || ruleManifest.size > 8 * 1024) {
      result.textContent = 'Choose the original release HTML and its small capture manifest.';
      return;
    }
    submit.disabled = true;
    html.disabled = true;
    manifest.disabled = true;
    result.textContent = '';
    try {
      const verified = await verify(new Uint8Array(await archive.arrayBuffer()), JSON.parse(await ruleManifest.text()));
      if (Date.parse(verified.observedAt) > Date.now()) throw new Error('The capture time is in the future.');
      result.textContent = verified.outcome === 'unresolved' ? 'Unresolved. The captured release has no usable result for this rule.' :
        `Replay result: ${sideLabels[verified.outcome]} at ${verified.displayValue}. The supplied capture matches its digest and the pick rule.`;
    } catch {
      result.textContent = `The supplied capture could not be verified against the ${label} pick rule.`;
    } finally {
      submit.disabled = false;
      html.disabled = false;
      manifest.disabled = false;
    }
  });
  return form;
}

function pickCard(headline) {
  const { id, category, question, closesAt, source, sourceUrl, rule } = headline;
  const storageId = headline.termsSha256 ? `${id}:${headline.termsSha256}` : id;
  let pick = getSavedPick(storageId);
  const closeTime = Date.parse(closesAt);
  const isOpen = () => Date.now() < closeTime;
  const card = element('article', '', 'panel headline-pick');
  card.id = id;
  card.classList.toggle('shared-pick', id === openedId);
  const heading = element('h3', question);
  heading.id = `${id}-question`;
  card.setAttribute('aria-labelledby', heading.id);
  const termsMatch = !headline.termsSha256 || url.searchParams.get('terms') === headline.termsSha256;
  const shared = id === openedId && sharedSide && termsMatch
    ? element('p', `Shared pick: ${sideLabels[sharedSide]}`, 'headline-shared') : null;
  const deadline = element('p', '', 'headline-deadline');
  const actions = element('div', '', 'headline-actions');
  const options = element('div', '', 'headline-options');
  options.setAttribute('role', 'group');
  options.setAttribute('aria-label', 'Your prediction');
  const choices = Object.entries(sideLabels).map(([side, label]) => {
    const choose = element('button', label, 'button quiet');
    choose.type = 'button';
    choose.addEventListener('click', () => {
      if (isOpen()) {
        pick = side;
        try { localStorage.setItem(storagePrefix + storageId, side); } catch { /* Device storage is optional. */ }
      }
      status.textContent = '';
      copyField.hidden = true;
      update();
    });
    options.append(choose);
    return [side, choose];
  });

  const share = element('button', 'Share my pick', 'button quiet');
  share.type = 'button';
  share.addEventListener('click', async () => {
    const side = pick;
    if (!side) return;
    const link = pickLink(headline, side).href;
    copyField.hidden = true;
    status.textContent = '';
    try {
      if (navigator.share) await navigator.share({ title: 'Aura Picks', text: `${question} I pick ${sideLabels[side]}.`, url: link });
      else {
        await navigator.clipboard.writeText(link);
        status.textContent = `${sideLabels[side]} pick link copied.`;
      }
    } catch (error) {
      if (error.name === 'AbortError') return;
      copyField.value = link;
      copyField.hidden = false;
      copyField.focus();
      copyField.select();
      status.textContent = 'Copy the selected pick link.';
    }
  });
  const post = element('a', 'Post on X', 'headline-source-link');
  post.target = '_blank';
  post.rel = 'noopener noreferrer';
  actions.append(share, post);

  const resolution = element('details', '', 'headline-rules');
  const link = element('a', `Check ${source}`, 'headline-source-link');
  link.href = sourceUrl;
  link.target = '_blank';
  link.rel = 'noopener noreferrer';
  resolution.append(element('summary', 'What decides it?'),
    element('p', `${rule} If the source publishes no clear result, the pick stays unresolved.`), link);
  if (headline.replay) resolution.append(evidenceReplayForm(headline.replay));
  const upcomingReplay = headline.event && upcomingReplayControls(headline.event, headline.termsSha256);
  if (upcomingReplay) resolution.append(upcomingReplay.section);
  const state = headline.event?.ruleData.state;
  card.append(element('p', state ? `${category} · ${state}` : category, 'headline-category'), heading);
  if (shared) card.append(shared);
  card.append(deadline, options, actions, resolution);

  function update() {
    const open = isOpen();
    const side = pick;
    deadline.textContent = open ? `Picks close ${dateFormat.format(closeTime)}` :
      headline.event ? 'Picks closed. Open the rule to replay the outcome.' : 'Picks closed. Check the official source for the outcome.';
    actions.hidden = !side;
    for (const [choice, button] of choices) {
      button.disabled = !open;
      button.setAttribute('aria-pressed', String(choice === side));
    }
    if (side) {
      const composer = new URL('https://x.com/intent/tweet');
      composer.search = new URLSearchParams({ text: `${question} I pick ${sideLabels[side]}. What’s your pick?`, url: pickLink(headline, side).href });
      post.href = composer.href;
    }
    upcomingReplay?.update();
  }
  update();
  return { card, update };
}

const topic = url.searchParams.get('topic');
let community;
if (openedId && topic && topic.length <= 1_600) {
  try {
    const candidate = await communityTopic(JSON.parse(topic));
    if (candidate.id === openedId) community = candidate;
  } catch { /* Invalid shared terms leave the regular board available. */ }
}
let cards = [];
let renderedIds = '';
let renderRequest = 0;
async function renderPicks() {
  const request = ++renderRequest;
  const preceding = [...await scheduledHeadlines(), ...headlines];
  if (request !== renderRequest) return;
  const opened = preceding.find(headline => headline.id === openedId) ?? community;
  const topics = opened ? [opened, ...preceding.filter(headline => headline !== opened)] : preceding;
  const nextIds = topics.map(headline => headline.id).join(',');
  if (nextIds === renderedIds) return;
  if (openedId && !opened) status.textContent = 'This pick link is invalid.';
  if (opened?.event && sharedSide && url.searchParams.get('terms') !== opened.termsSha256) {
    status.textContent = 'This shared pick uses a different rule fingerprint.';
  }
  const expanded = new Set(cards.filter(({ card }) => card.querySelector('details')?.open).map(({ card }) => card.id));
  cards = topics.map(pickCard);
  for (const { card } of cards) {
    if (expanded.has(card.id)) card.querySelector('details').open = true;
  }
  board.replaceChildren(...cards.map(({ card }) => card));
  renderedIds = nextIds;
}
await renderPicks();
weatherView.addEventListener('change', () => {
  const next = new URL(window.location.href);
  if (weatherView.value === 'featured') next.searchParams.delete('state');
  else next.searchParams.set('state', weatherView.value);
  history.replaceState(history.state, '', next);
  renderPicks().catch(() => {});
});
window.setInterval(() => { for (const { update } of cards) update(); }, 15_000);
window.setInterval(() => { renderPicks().catch(() => {}); }, 60_000);

const creator = document.getElementById('pick-create-form');
const createStatus = document.getElementById('pick-create-status');
creator.addEventListener('submit', async event => {
  event.preventDefault();
  const submit = event.submitter;
  submit.disabled = true;
  createStatus.textContent = '';
  try {
    const input = Object.fromEntries(new FormData(creator));
    const closes = Date.parse(input.closesAt);
    if (!Number.isFinite(closes) || closes <= Date.now()) throw new Error('Choose a closing time in the future.');
    const challenge = await communityTopic({ ...input, closesAt: new Date(closes).toISOString() });
    window.location.assign(pickLink(challenge).href);
  } catch (error) {
    createStatus.textContent = error.message;
  } finally {
    submit.disabled = false;
  }
});
