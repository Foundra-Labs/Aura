import { cpiPickArchiveLimit, cpiPickRule, replayCpiPick } from './aura-cpi-pick.mjs';
import { fedPickArchiveLimit, fedPickRule, replayFedPick } from './aura-fed-pick.mjs';
import { readUpcomingArchive, readUpcomingBytes, replayUpcomingEvidence,
  upcomingArchiveLimit, upcomingTermsSha256 } from './aura-upcoming-evidence.mjs';
import { findUpcomingEvent, upcomingPickEvents } from './aura-upcoming-events.mjs';
import { stateWeatherCities } from './aura-state-weather-cities.mjs';
import { boardEventOpen } from './aura-board-wager.mjs';
import { currentOfferQuote, quoteMoneyline, watchOfferQuotes } from './aura-live-quote-feed.mjs';
import { temperatureDisplay, temperatureRuleText, temperatureSideLabels } from './aura-temperature-display.mjs';

async function scheduledHeadlines() {
  const scheduled = upcomingPickEvents();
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
const spotlight = document.getElementById('pick-spotlight');
const featuredBoard = document.getElementById('featured-pick');
const closingSoon = document.getElementById('pick-closing');
const closingList = document.getElementById('pick-closing-list');
const categories = document.getElementById('pick-categories');
const statusView = document.getElementById('pick-status-view');
const pickCount = document.getElementById('pick-count');
const pickEmpty = document.getElementById('pick-empty');
const pickListTitle = document.getElementById('pick-list-title');
const showMore = document.getElementById('pick-show-more');
const status = document.getElementById('pick-share-status');
const copyField = document.getElementById('pick-share-link');
const url = new URL(window.location.href);
const openedId = url.searchParams.get('pick');
const weatherView = document.getElementById('weather-state');
const leagueView = document.getElementById('sports-league');
for (const { state, stateName, city } of stateWeatherCities) {
  const option = element('option', `${stateName} · ${city}`);
  option.value = state;
  weatherView.append(option);
}
const requestedView = url.searchParams.get('state');
if ([...weatherView.options].some(option => option.value === requestedView)) weatherView.value = requestedView;
const categoryOrder = ['Weather', 'Space weather', 'Sports', 'Earth science', 'Economy', 'Politics', 'Community'];
const categoryKeyOf = category => category.toLowerCase().replaceAll(' ', '-');
const requestedCategory = ['All', ...categoryOrder].find(category => categoryKeyOf(category) === url.searchParams.get('category'));
let activeCategory = requestedCategory ?? (requestedView && weatherView.value !== 'featured' ? 'Weather' : 'All');
let activeLeague = url.searchParams.get('league') ?? '';
const firstPageSize = 8;
let showAllRows = false;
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

function upcomingReplayControls(event, termsHash, labels) {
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
  const receipt = element('a', 'Open evidence receipt', 'headline-source-link');
  receipt.hidden = true;
  actions.append(check, download, receipt);
  const message = element('p', '', 'official-release-digest');
  message.setAttribute('role', 'status');
  section.append(actions, message);
  let checking = false;
  let downloadUrl;
  function update() {
    check.disabled = checking || Date.now() < Date.parse(event.resolvesAfter);
  }
  async function showReceipt(bytes, verifiedDownloadUrl) {
    try {
      const { noaaReceiptPath, verifyNoaaReceipt } = await import('./aura-noaa-receipt.mjs');
      if (!noaaReceiptPath(event.id)) return;
      const result = await verifyNoaaReceipt(new Uint8Array(bytes), { expectedTermsSha256: termsHash });
      if (result.id !== event.id || verifiedDownloadUrl !== downloadUrl) return;
      const viewer = new URL('/receipts/', url.origin);
      viewer.searchParams.set('event', event.id);
      viewer.hash = 'sha256=' + result.receiptSha256;
      receipt.href = viewer.href;
      receipt.hidden = false;
    } catch {
      // The original replay is still available when the receipt cannot be generated.
    }
  }
  check.addEventListener('click', async () => {
    if (check.disabled) return;
    checking = true;
    update();
    download.hidden = true;
    receipt.hidden = true;
    receipt.removeAttribute('href');
    if (downloadUrl) {
      URL.revokeObjectURL(downloadUrl);
      downloadUrl = undefined;
      download.removeAttribute('href');
    }
    message.textContent = 'Checking the archived evidence…';
    try {
      const response = await fetch(endpoint, { credentials: 'omit', signal: AbortSignal.timeout(10_000) });
      if (response.status === 404) {
        const body = await readUpcomingBytes(response, 4096);
        const { status } = JSON.parse(new TextDecoder('utf-8', { fatal: true }).decode(body));
        if (!['pending', 'awaiting_capture', 'unresolved'].includes(status)) throw new Error('Archive unavailable');
        message.textContent = status === 'unresolved'
          ? 'Unresolved. No usable record was captured within the collection window.'
          : 'The verified capture is not available yet. Try again later.';
        return;
      }
      if (!response.ok) throw new Error('Archive unavailable');
      const bytes = await readUpcomingBytes(response, upcomingArchiveLimit);
      const archive = readUpcomingArchive(bytes);
      const result = await replayUpcomingEvidence(event, archive);
      message.textContent = `${labels[result.verdict]} · ${result.displayValue}. Capture SHA-256 ${result.evidenceSha256}`;
      downloadUrl = URL.createObjectURL(new Blob([bytes], { type: 'application/json' }));
      download.href = downloadUrl;
      download.hidden = false;
      void showReceipt(bytes, downloadUrl);
    } catch {
      message.textContent = 'The archived outcome could not be verified. Try again or check the source.';
    } finally {
      checking = false;
      update();
    }
  });
  update();
  function discard() {
    if (downloadUrl) URL.revokeObjectURL(downloadUrl);
    downloadUrl = undefined;
  }
  return { section, update, discard };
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

const categoryOf = headline => headline.category === 'Markets' ? 'Economy' : headline.category;
const pickIsOpen = headline => Date.now() < Date.parse(headline.closesAt);
const displayQuestion = headline => temperatureDisplay(headline.event)?.question ?? headline.question;

function pickCard(headline) {
  const { id, closesAt, source, sourceUrl, rule } = headline;
  const category = categoryOf(headline);
  const temperature = temperatureDisplay(headline.event);
  const question = displayQuestion(headline);
  const labels = temperature ? temperatureSideLabels : sideLabels;
  const storageId = headline.termsSha256 ? `${id}:${headline.termsSha256}` : id;
  let pick = getSavedPick(storageId);
  const closeTime = Date.parse(closesAt);
  const isOpen = () => Date.now() < closeTime;
  const card = element('article', '', 'headline-pick board-event');
  card.id = id;
  card.dataset.marketCategory = category;
  card.classList.toggle('shared-pick', id === openedId);
  const heading = element('h3', question);
  heading.id = `${id}-question`;
  heading.tabIndex = -1;
  card.setAttribute('aria-labelledby', heading.id);
  const termsMatch = !headline.termsSha256 || url.searchParams.get('terms') === headline.termsSha256;
  const shared = id === openedId && sharedSide && termsMatch
    ? element('p', `Shared pick: ${labels[sharedSide]}`, 'headline-shared') : null;
  const deadline = element('time', '', 'headline-deadline');
  deadline.dateTime = closesAt;
  const actions = element('div', '', 'headline-actions');
  const options = element('div', '', 'headline-options');
  options.setAttribute('role', 'group');
  options.setAttribute('aria-label', 'Your prediction');
  const choices = Object.entries(labels).map(([side, label]) => {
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
      if (navigator.share) await navigator.share({ title: 'Aura Picks', text: `${question} I pick ${labels[side]}.`, url: link });
      else {
        await navigator.clipboard.writeText(link);
        status.textContent = `${labels[side]} pick link copied.`;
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
  resolution.append(element('summary', 'Rules & evidence'),
    element('p', `${temperature ? temperatureRuleText(headline.event) : rule} If the source publishes no clear result, the pick stays unresolved.`), link);
  const scheduleUrl = headline.event?.ruleData.scheduleSnapshotUrl;
  if (scheduleUrl) {
    const schedule = element('a', 'Pinned schedule', 'headline-source-link');
    schedule.href = scheduleUrl;
    schedule.target = '_blank';
    schedule.rel = 'noopener noreferrer';
    resolution.append(schedule);
  }
  const attributionUrl = headline.event?.ruleData.sourcePageUrl;
  if (attributionUrl) {
    const attribution = element('a', 'Article and contributors', 'headline-source-link');
    attribution.href = attributionUrl;
    attribution.target = '_blank';
    attribution.rel = 'noopener noreferrer';
    resolution.append(attribution);
  }
  const { sourceLicense, sourceLicenseUrl } = headline.event?.ruleData ?? {};
  if (sourceLicense && sourceLicenseUrl) {
    const license = element('a', sourceLicense, 'headline-source-link');
    license.href = sourceLicenseUrl;
    license.target = '_blank';
    license.rel = 'noopener noreferrer';
    resolution.append(license);
  }
  if (!headline.event && headline.replay) resolution.append(evidenceReplayForm(headline.replay));
  const upcomingReplay = headline.event && upcomingReplayControls(headline.event, headline.termsSha256, labels);
  if (upcomingReplay) resolution.append(upcomingReplay.section);
  const state = headline.event?.ruleData.state;
  const copy = element('div', '', 'board-event-copy');
  const qualifier = state ?? headline.event?.leagueLabel;
  const label = qualifier ? `${category} · ${qualifier}` : category;
  copy.append(element('p', label, 'headline-category'), heading);
  copy.append(element('p', source, 'board-feature-source'));
  if (temperature) {
    const note = element('p', temperature.note, 'headline-shared');
    note.id = `${id}-temperature-rule`;
    copy.append(note);
    options.setAttribute('aria-describedby', note.id);
  }
  if (shared) copy.append(shared);
  const footer = element('div', '', 'board-event-footer');
  footer.append(resolution, actions);
  let devnet;
  let offerLine;
  if (headline.event) {
    const ticket = new URL('/markets/', url.origin);
    ticket.searchParams.set('event', id);
    ticket.hash = 'create';
    devnet = element('a', 'Test wager', 'board-devnet-link');
    devnet.href = ticket.href;
    devnet.setAttribute('aria-label', 'Draft a test SOL wager for ' + question);
    offerLine = element('p', '', 'board-offer-quote');
    footer.append(devnet, offerLine);
  }
  card.append(copy, deadline, options, footer);

  function updateQuote() {
    if (!offerLine) return;
    const { quote } = currentOfferQuote(id, headline.termsSha256);
    offerLine.hidden = devnet.hidden || !quote;
    if (offerLine.hidden) return;
    const odds = quoteMoneyline(quote);
    const line = temperature
      ? odds.replace('Yes ', labels.yes + ' ').replace(' / No ', ' / ' + labels.no + ' ')
      : odds;
    const text = 'Signed test odds · ' + line;
    if (offerLine.textContent !== text) offerLine.textContent = text;
  }

  function update() {
    const open = isOpen();
    const side = pick;
    deadline.textContent = `${open ? 'Closes' : 'Closed'} ${dateFormat.format(closeTime)}`;
    actions.hidden = !side;
    if (devnet) devnet.hidden = !boardEventOpen(headline.event);
    updateQuote();
    for (const [choice, button] of choices) {
      button.disabled = !open;
      button.setAttribute('aria-pressed', String(choice === side));
    }
    if (side) {
      const composer = new URL('https://x.com/intent/tweet');
      composer.search = new URLSearchParams({ text: `${question} I pick ${labels[side]}. What’s your pick?`, url: pickLink(headline, side).href });
      post.href = composer.href;
    }
    upcomingReplay?.update();
  }
  update();
  return { card, heading, update, updateQuote, discard: () => upcomingReplay?.discard() };
}

const topic = url.searchParams.get('topic');
let community;
if (openedId && topic && topic.length <= 1_600) {
  try {
    const candidate = await communityTopic(JSON.parse(topic));
    if (candidate.id === openedId) community = candidate;
  } catch { /* Invalid shared terms leave the regular board available. */ }
}
const cards = new Map();
let renderedKey = '';
let categoryKey;
let leagueKey;
let renderRequest = 0;
let firstHiddenId;
let focusMore = false;

function setCategories(topics) {
  const available = categoryOrder.filter(category => topics.some(topic => categoryOf(topic) === category));
  if (activeCategory !== 'All' && !available.includes(activeCategory)) activeCategory = 'All';
  const key = available.join(',');
  if (categoryKey !== key) {
    const buttons = ['All', ...available].map(category => {
      const button = element('button', category === 'All' ? 'All categories' : category);
      button.type = 'button';
      button.dataset.category = category;
      return button;
    });
    categories.replaceChildren(...buttons);
    categoryKey = key;
  }
  for (const button of categories.children) {
    button.setAttribute('aria-pressed', String(button.dataset.category === activeCategory));
  }
  document.getElementById('weather-filter').hidden = !['All', 'Weather'].includes(activeCategory);
  document.getElementById('sports-filter').hidden = activeCategory !== 'Sports';
}

function setLeagues(topics) {
  const leagues = new Map(topics.filter(topic => topic.event?.leagueKey)
    .map(({ event }) => [event.leagueKey, event.leagueLabel]));
  const entries = [...leagues].sort((left, right) => left[1].localeCompare(right[1]));
  const key = entries.map(([key]) => key).join(',');
  if (leagueKey === key) return;
  const options = [['', 'All leagues'], ...entries].map(([value, label]) => {
    const option = element('option', label);
    option.value = value;
    return option;
  });
  leagueView.replaceChildren(...options);
  leagueView.value = leagues.has(activeLeague) ? activeLeague : '';
  leagueKey = key;
}

function matchesFilters(topic, featuredStates) {
  if (activeCategory !== 'All' && categoryOf(topic) !== activeCategory) return false;
  if (activeCategory === 'Sports' && leagueView.value && topic.event?.leagueKey !== leagueView.value) return false;
  if (statusView.value === 'open' && !pickIsOpen(topic)) return false;
  if (statusView.value === 'closed' && pickIsOpen(topic)) return false;
  const state = topic.event?.ruleData.state;
  return !state || weatherView.value === 'all' || weatherView.value === state ||
    (weatherView.value === 'featured' && featuredStates.has(state));
}

function entryFor(topic) {
  if (!cards.has(topic.id)) cards.set(topic.id, pickCard(topic));
  return cards.get(topic.id);
}

function firstByCategory(topics) {
  const leading = new Map();
  for (const topic of topics) {
    const category = categoryOf(topic);
    if (!leading.has(category)) leading.set(category, topic);
  }
  return [...leading.values()];
}

function closingPick(topic) {
  const category = categoryOf(topic);
  const item = element('li', '');
  const link = element('a', '', 'board-closing-link');
  link.href = pickLink(topic).href;
  const time = element('time', dateFormat.format(Date.parse(topic.closesAt)));
  time.dateTime = topic.closesAt;
  const label = element('span', '', 'board-closing-meta');
  label.append(element('span', category, 'headline-category'), time);
  const arrow = element('span', '', 'board-link-arrow');
  arrow.setAttribute('aria-hidden', 'true');
  link.append(label, element('span', displayQuestion(topic), 'board-closing-question'), arrow);
  item.append(link);
  return item;
}

async function renderPicks() {
  const request = ++renderRequest;
  const preceding = [...await scheduledHeadlines(), ...headlines];
  if (request !== renderRequest) return;
  const opened = preceding.find(headline => headline.id === openedId) ?? community;
  const topics = community ? [...preceding, community] : preceding;
  setCategories(topics);
  setLeagues(topics);
  const active = new Set(topics.map(topic => topic.id));
  for (const [id, entry] of cards) {
    if (active.has(id)) continue;
    entry.discard();
    cards.delete(id);
  }
  const first = (Math.floor(Date.now() / 86_400_000) * 6) % stateWeatherCities.length;
  const featuredStates = new Set([...stateWeatherCities, ...stateWeatherCities].slice(first, first + 6).map(city => city.state));
  const matches = topics.filter(topic => matchesFilters(topic, featuredStates));
  const lead = opened ?? (activeCategory === 'All' && statusView.value === 'open'
    ? matches.find(topic => categoryOf(topic) === 'Space weather') ?? matches[0]
    : undefined);
  const remaining = matches.filter(topic => topic.id !== lead?.id);
  const unfiltered = activeCategory === 'All' && statusView.value === 'open';
  const leading = unfiltered ? firstByCategory(remaining) : [];
  const soon = lead && !opened ? leading.slice(0, 3) : [];
  const rows = [...new Set([...leading, ...remaining])];
  firstHiddenId = rows[firstPageSize]?.id;
  const visibleRows = showAllRows ? rows : rows.slice(0, firstPageSize);
  const nextKey = JSON.stringify([activeCategory, leagueView.value, statusView.value, lead?.id, rows.length,
    visibleRows.map(topic => topic.id), soon.map(topic => topic.id)]);
  if (nextKey === renderedKey) return;
  if (openedId && !opened) status.textContent = 'This pick link is invalid.';
  if (opened?.event && sharedSide && url.searchParams.get('terms') !== opened.termsSha256) {
    status.textContent = 'This shared pick uses a different rule fingerprint.';
  }
  const focus = document.activeElement;
  const focusInRows = board.contains(focus) || spotlight.contains(focus);
  spotlight.hidden = !lead;
  featuredBoard.hidden = !lead;
  closingSoon.hidden = !soon.length;
  const nextClosingIds = soon.map(topic => topic.id).join(',');
  if (closingList.dataset.picks !== nextClosingIds) {
    closingList.dataset.picks = nextClosingIds;
    closingList.replaceChildren(...soon.map(closingPick));
  }
  if (lead) {
    const { card } = entryFor(lead);
    if (card.parentElement !== featuredBoard) featuredBoard.replaceChildren(card);
  } else {
    featuredBoard.replaceChildren();
  }
  const rowNodes = visibleRows.map(topic => entryFor(topic).card);
  if (rowNodes.length !== board.children.length || rowNodes.some((card, index) => card !== board.children[index])) {
    board.replaceChildren(...rowNodes);
  }
  const qualifier = activeCategory === 'Sports' ? ` ${leagueView.value ? leagueView.selectedOptions[0].text : 'sports'}` : '';
  pickListTitle.textContent = ({ open: 'Upcoming', closed: 'Closed', all: 'All' }[statusView.value]) + qualifier + ' picks';
  pickCount.textContent = `${rows.length} ${rows.length === 1 ? 'pick' : 'picks'}`;
  pickEmpty.hidden = rows.length !== 0;
  pickEmpty.textContent = lead && matches.length ? 'The current pick is featured above.' : 'No picks match these filters.';
  showMore.hidden = rows.length <= firstPageSize;
  showMore.textContent = showAllRows ? 'Show fewer picks' : `Show ${Math.max(0, rows.length - firstPageSize)} more picks`;
  renderedKey = nextKey;
  if (focusMore) {
    focusMore = false;
    const newHeading = showAllRows && cards.get(firstHiddenId)?.heading;
    if (newHeading) newHeading.focus();
    else pickListTitle.focus({ preventScroll: true });
  } else if (focusInRows && focus !== document.activeElement) {
    const target = focus.isConnected ? focus : pickListTitle;
    target.focus({ preventScroll: true });
  }
}
await renderPicks();
watchOfferQuotes(() => { for (const { updateQuote } of cards.values()) updateQuote(); },
  () => !board.closest('[data-board-view]').hidden);

function saveFilters() {
  const next = new URL(location.href);
  next.searchParams.set('category', categoryKeyOf(activeCategory));
  if (weatherView.value === 'featured') next.searchParams.delete('state');
  else next.searchParams.set('state', weatherView.value);
  if (activeCategory === 'Sports' && leagueView.value) next.searchParams.set('league', leagueView.value);
  else next.searchParams.delete('league');
  history.replaceState(history.state, '', next);
}

categories.addEventListener('click', event => {
  const category = event.target.closest('button[data-category]')?.dataset.category;
  if (!category || category === activeCategory) return;
  activeCategory = category;
  showAllRows = false;
  saveFilters();
  renderPicks().catch(() => {});
});
statusView.addEventListener('change', () => {
  showAllRows = false;
  renderPicks().catch(() => {});
});
showMore.addEventListener('click', () => {
  showAllRows = !showAllRows;
  focusMore = true;
  renderPicks().catch(() => {});
});
weatherView.addEventListener('change', () => {
  saveFilters();
  showAllRows = false;
  renderPicks().catch(() => {});
});
leagueView.addEventListener('change', () => {
  activeLeague = leagueView.value;
  saveFilters();
  showAllRows = false;
  renderPicks().catch(() => {});
});
window.setInterval(() => {
  const focused = document.activeElement;
  const heading = focused?.closest('.board-event')?.querySelector('h3');
  for (const { update } of cards.values()) update();
  if (heading && (focused.matches(':disabled') || document.activeElement !== focused)) {
    heading.focus({ preventScroll: true });
  }
}, 15_000);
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
