import { createWalletAccess } from '../direct/direct-wallet.js';
import { hex, requireValue, solText, solToLamports, toBase64 } from '../direct/direct-wire.js';
import { createMarketChain, documentChecks, readMarketInvite, shareMarketInvite } from './aura-market-chain.js';
import { blockMarketQuestion, draftFromPost, marketTerms, previewBlockQuestion, readBlockTerms, templates } from './aura-market-catalog.js';
import { mountLiveChallenges } from './aura-live-challenges-ui.js';
import { PROOF_MARKET_BINARY_SHA256, PROOF_MARKET_PROGRAM } from './aura-market-deployment.js';
import { validSourcePin, sourceScheduleFields } from './market-source-pin.js';
import { matchStakeCaps } from './aura-stake-match.js';
import { americanOdds, readWagerPricing, wagerPricing } from './aura-moneyline.js';
import { boardEventOpen, getBoardWagerEvent, makeBoardWagerTerms, readBoardWagerTerms,
  replayBoardWagerEvidence } from './aura-board-wager.mjs';
import { readUpcomingBytes, upcomingEvidenceLimit, upcomingTermsSha256 } from './aura-upcoming-evidence.mjs';
import { upcomingPickEvents } from './aura-upcoming-events.mjs';
import { currentOfferQuote, publishOfferQuote, watchOfferQuotes } from './aura-live-quote-feed.mjs';
import { temperatureDisplay, temperatureRuleText, temperatureSideLabels } from './aura-temperature-display.mjs';
import { makeWalletReplyLink, makeWalletRequestLink, readWalletRequestLink } from './aura-wallet-request-link.mjs';
import { devnetReporterRosterPath, parseDevnetReporterRoster } from './aura-reporter-roster.mjs';

const el = id => document.getElementById(id);
const value = id => el(id).value.trim();
const chain = createMarketChain(PROOF_MARKET_PROGRAM, undefined, PROOF_MARKET_BINARY_SHA256);
let template;
let liveChallenge;
let boardEvent;
let boardTermsHash;
let awaitingInitialStakes = false;
let draftRevision = 0;
let reviewOnConnect;
let automaticPublisherOwner;
let listedReporterGroup;
let selectedReporterGroup;
let reporterLookup;
let walletRequest;
let requestMaker;
let outgoing;
let incoming;
let fundedInvite;
let inviteRevision = 0;
let settlement;
let proofFiles;
let suppliedDocuments;
let sourceEvidence;
let checkRevision = 0;
let watchedMarket;
let watchTimer;
let watchRevision = 0;
const archiveLimit = 4 * Math.ceil(upcomingEvidenceLimit / 3) + 32_768;
const maxProofBundle = 4 * Math.ceil(archiveLimit / 3) + 32_768;
const walletRequestKey = 'foundra.aura.pending-wallet-request.v1';
const publishersKey = 'foundra.aura.saved-publishers.v1';

function notice(id, message = '', error = false) {
  const target = el(id);
  target.textContent = message;
  target.classList.toggle('error', error);
  target.hidden = !message;
}

function details(target, pairs) {
  target.replaceChildren(...pairs.map(([label, content]) => {
    const item = document.createElement('div');
    const term = document.createElement('dt');
    const description = document.createElement('dd');
    term.textContent = label;
    description.textContent = content;
    item.append(term, description);
    return item;
  }));
}

async function action(button, status, operation) {
  if (button.disabled) return;
  button.disabled = true;
  notice(status);
  try { await operation(); }
  catch (error) { notice(status, error.message, true); }
  finally { button.disabled = false; }
}

const wallet = createWalletAccess(() => {
  const maker = el('draft-maker-wallet');
  const address = wallet.account?.address ?? '';
  const resume = address && reviewOnConnect === draftRevision;
  reviewOnConnect = undefined;
  if (maker.value !== address) {
    maker.value = address;
    discardDraftReview();
  }
  el('draft-connect-wallet').hidden = Boolean(address);
  restoreSavedPublishers(address);
  syncReporterGroup();
  updatePublisherLabel();
  updateWalletReply();
  el('publish-report').hidden = settlement?.record.status !== 'funded' ||
    !settlement.record.publishers.includes(wallet.account?.address);
  updateAcceptButton();
  if (resume) {
    const revision = draftRevision;
    queueMicrotask(() => {
      if (revision === draftRevision && wallet.account?.address === address && !el('create').closest('[data-board-view]').hidden) {
        el('market-form').requestSubmit(el('review-draft'));
      }
    });
  }
});

el('draft-connect-wallet').addEventListener('click', () => wallet.prompt());

function connected() {
  if (!wallet.account) { wallet.prompt(); return undefined; }
  return wallet.account.address;
}

function node(tag, string, className) {
  const element = document.createElement(tag);
  element.textContent = string;
  if (className) element.className = className;
  return element;
}

function discardDraftReview() {
  draftRevision += 1;
  reviewOnConnect = undefined;
  outgoing = undefined;
  el('market-review').hidden = true;
  el('share-offer').hidden = true;
}

const stake = id => BigInt(solToLamports(value(id)));
const yesNo = { yes: 'Yes', no: 'No' };
const eventSides = event => temperatureDisplay(event) ? temperatureSideLabels : yesNo;
const oddsText = (yes, no, sides = yesNo) =>
  `${sides.yes} ${americanOdds(yes, no)} / ${sides.no} ${americanOdds(no, yes)}`;
const publishedText = (quote, sides) => oddsText(BigInt(quote.yesBps), BigInt(10000 - quote.yesBps), sides) +
  ` (${(quote.yesBps / 100).toFixed(2)}% ${sides.yes})`;
const publishedKind = quote => quote.kind === 'last-trade' ? 'last trade' : 'published indication';

function updateDraftPayoff() {
  const summary = el('market-payoff');
  const presets = [...el('draft-stake-presets').querySelectorAll('[data-stake]')];
  try {
    const yes = stake('market-yes-stake');
    const no = stake('market-no-stake');
    requireValue(yes + no <= (1n << 64n) - 1n, 'Wager total is outside the supported range.');
    el('market-winner-payout').textContent = solText(yes + no);
    el('market-yes-profit').textContent = '+' + solText(no);
    el('market-no-profit').textContent = '+' + solText(yes);
    summary.hidden = false;
    for (const preset of presets) preset.setAttribute('aria-pressed', String(yes === no && String(yes) === preset.dataset.stake));
  } catch {
    summary.hidden = true;
    for (const preset of presets) preset.setAttribute('aria-pressed', 'false');
  }
}

function setDraftSides(sides, note = '') {
  el('draft-yes-label').textContent = `Your ${sides.yes} stake`;
  el('draft-no-label').textContent = `Their ${sides.no} stake`;
  el('draft-yes-wallet-label').textContent = `Your ${sides.yes} wallet`;
  el('draft-no-wallet-label').textContent = `Invitee’s ${sides.no} wallet`;
  el('draft-yes-profit-label').textContent = `${sides.yes} profit`;
  el('draft-no-profit-label').textContent = `${sides.no} profit`;
  notice('draft-temperature-note', note);
}

function setDraftStakes(yes, no) {
  el('market-yes-stake').value = solText(yes).replace(/ SOL$/, '');
  el('market-no-stake').value = solText(no).replace(/ SOL$/, '');
  updateDraftPayoff();
}

function selectTemplate(selected, question = selected.question) {
  template = selected;
  liveChallenge = undefined;
  boardEvent = undefined;
  boardTermsHash = undefined;
  awaitingInitialStakes = false;
  requestMaker = undefined;
  resetReporterGroup();
  el('draft-wallet-request').hidden = true;
  el('request-invitee-wallet').hidden = true;
  el('draft-free-pick').hidden = true;
  el('draft-rule-details').open = true;
  setDraftSides(yesNo);
  el('draft-live-quote').hidden = true;
  el('draft-public-quote').hidden = true;
  el('publish-board-quote').checked = false;
  el('challenge-deadlines').hidden = true;
  el('board-wager-deadlines').hidden = true;
  el('relative-deadlines').hidden = false;
  const nativeBlock = selected.id === 'block';
  discardDraftReview();
  el('create').hidden = false;
  el('market-question').value = nativeBlock ? blockMarketQuestion(25) : question;
  el('market-question').readOnly = nativeBlock;
  el('market-target').readOnly = false;
  el('market-target').value = nativeBlock ? '25' : '';
  el('market-target').placeholder = selected.hint;
  el('market-target').inputMode = nativeBlock ? 'numeric' : 'text';
  el('market-target-label').textContent = selected.target;
  el('draft-source').textContent = selected.rule ? `${selected.source}. ${selected.rule}` : 'Describe what will settle the market.';
  el('market-accept').value = '2250';
  el('market-observe').value = '9000';
  el('market-report').value = '9000';
  el('match-payout').value = '';
  setDraftStakes(200_000n, 200_000n);
  el('create').scrollIntoView({ block: 'start' });
  el(nativeBlock ? 'market-target' : 'market-question').focus({ preventScroll: true });
  notice('draft-notice');
}

function selectBoardEvent(event) {
  if (boardEvent?.id === event.id) {
    el('create').scrollIntoView({ block: 'start' });
    return;
  }
  const temperature = temperatureDisplay(event);
  selectTemplate({ id: 'board-pick', question: temperature?.question ?? event.question, target: 'Locked decision rule',
    hint: 'Registry rule', source: event.sourceLabel, rule: event.rule });
  boardEvent = event;
  setDraftSides(eventSides(event), temperature?.note);
  el('request-invitee-wallet').hidden = !boardEventOpen(event);
  el('draft-rule-details').open = false;
  awaitingInitialStakes = true;
  if (boardEventOpen(event)) {
    if (!Array.from(el('draft-event').options).some(option => option.value === event.id)) addDraftEventOption(event);
    el('draft-event').value = event.id;
    el('draft-from-event').disabled = false;
  }
  el('draft-live-quote').hidden = false;
  el('draft-public-quote').hidden = false;
  showDraftQuote();
  void upcomingTermsSha256(event).then(hash => {
    if (boardEvent !== event) return;
    boardTermsHash = hash;
    showDraftQuote();
  }, () => {});
  el('market-question').readOnly = true;
  el('market-target').readOnly = true;
  el('market-target').value = temperatureRuleText(event);
  el('draft-source').textContent = `Locked source · ${event.sourceLabel}`;
  void loadReporterGroup(event);
  const freePick = el('draft-free-pick');
  freePick.href = `/markets/?${new URLSearchParams({ pick: event.id })}#picks`;
  freePick.hidden = false;
  el('relative-deadlines').hidden = true;
  const deadlines = el('board-wager-deadlines');
  deadlines.textContent = `Pick closes ${event.closesAt}. The ticket quotes an earlier funding slot and a reporting window for the official archive. The program closes after the report slot.`;
  deadlines.hidden = false;
  const focusTicket = () => requestAnimationFrame(() => {
    if (boardEvent !== event || el('create').closest('[data-board-view]').hidden) return;
    if (location.hash === '#create') el('create').scrollIntoView({ block: 'start' });
    if ([document.body, el('market-question')].includes(document.activeElement) && location.hash === '#create') {
      (wallet.account ? el('market-opponent') : el('draft-connect-wallet')).focus({ preventScroll: true });
    }
  });
  if (document.readyState === 'complete') focusTicket();
  else window.addEventListener('load', focusTicket, { once: true });
  if (!boardEventOpen(event)) notice('draft-notice', 'This pick is too close to its deadline or already closed. Choose a new pick.', true);
}

function showDraftQuote() {
  if (!boardEvent) return;
  const open = boardEventOpen(boardEvent);
  const { status, quote } = open && boardTermsHash ? currentOfferQuote(boardEvent.id, boardTermsHash) : { status: 'loading' };
  const message = el('draft-quote-message');
  const sides = eventSides(boardEvent);
  if (awaitingInitialStakes && status !== 'loading') {
    awaitingInitialStakes = false;
    if (quote) setDraftStakes(quote.yesStake, quote.noStake);
  }
  const text = !open ? 'Test wager drafting has closed for this event.' : quote
    ? `Latest signed test offer · ${oddsText(quote.yesStake, quote.noStake, sides)} · ${solText(quote.yesStake)} ${sides.yes} / ${solText(quote.noStake)} ${sides.no}`
    : ({
      loading: 'Checking the latest signed test offer…',
      none: 'No signed test quote for this event.',
      unavailable: 'Signed test quotes are unavailable.',
    })[status];
  if (message.textContent !== text) message.textContent = text;
  const use = el('use-latest-quote');
  if (!quote && document.activeElement === use) message.focus({ preventScroll: true });
  use.disabled = !quote;
}

el('use-latest-quote').addEventListener('click', () => {
  const quote = boardEventOpen(boardEvent) && boardTermsHash && currentOfferQuote(boardEvent.id, boardTermsHash).quote;
  if (!quote) { showDraftQuote(); return; }
  awaitingInitialStakes = false;
  discardDraftReview();
  setDraftStakes(quote.yesStake, quote.noStake);
  notice('draft-notice', 'Signed quote stakes applied. Review the exact terms and your new offer before signing.');
});

function addDraftEventOption(event) {
  const option = node('option', temperatureDisplay(event)?.question ?? event.question);
  option.value = event.id;
  el('draft-event').append(option);
}

function selectedDraftEvent() {
  const event = getBoardWagerEvent(value('draft-event'));
  return boardEventOpen(event) ? event : null;
}

const openDraftEvents = upcomingPickEvents().filter(event => boardEventOpen(event));
openDraftEvents.forEach(addDraftEventOption);
el('draft-event').addEventListener('change', () => {
  el('draft-from-event').disabled = !selectedDraftEvent();
});
el('draft-from-event').addEventListener('click', () => {
  const event = selectedDraftEvent();
  if (!event) {
    el('draft-from-event').disabled = true;
    return;
  }
  const next = new URL(location.href);
  next.searchParams.delete('market');
  next.searchParams.delete('quote');
  next.searchParams.delete('challenge');
  next.searchParams.set('event', event.id);
  next.hash = 'create';
  history.replaceState(history.state, '', next);
  selectBoardEvent(event);
});

el('draft-from-solana').addEventListener('click', () => selectTemplate(templates[0]));
function selectLiveChallenge(challenge) {
  selectTemplate(templates[0]);
  liveChallenge = challenge;
  el('market-question').value = blockMarketQuestion(challenge.minimumTransactions);
  el('market-target').value = String(challenge.minimumTransactions);
  el('market-target').readOnly = true;
  el('relative-deadlines').hidden = true;
  el('challenge-deadlines').hidden = false;
  el('challenge-deadlines').textContent = `Fund before slot ${challenge.acceptBy}. Observe slots ${challenge.cutoff}–${challenge.cutoff + 63}. Report before slot ${challenge.reportBy}.`;
  el('market-opponent').focus({ preventScroll: true });
}
const testTools = el('test-tools');
if (new URLSearchParams(window.location.search).has('challenge') || window.location.hash === '#challenges') testTools.open = true;
if (testTools.open) mountLiveChallenges(selectLiveChallenge);
else {
  testTools.addEventListener('toggle', function startWalletTests() {
    if (!testTools.open) return;
    testTools.removeEventListener('toggle', startWalletTests);
    mountLiveChallenges(selectLiveChallenge);
  });
}

function renderCatalog(category) {
  for (const button of el('market-filters').children) {
    const active = button.textContent === category;
    button.setAttribute('aria-pressed', active);
    button.classList.toggle('active', active);
  }
  el('market-grid').replaceChildren(...templates.filter(item => category === 'All' || item.category === category).map(item => {
    const card = node('article', '', 'panel market-card');
    const button = node('button', 'Use template', 'button quiet');
    button.type = 'button';
    button.addEventListener('click', () => selectTemplate(item));
    card.append(node('span', item.category, 'market-category'), node('h3', item.name), node('p', item.question),
      node('p', item.source, 'market-source'), button);
    return card;
  }));
}

for (const category of ['All', ...new Set(templates.map(item => item.category))]) {
  const button = node('button', category, 'filter');
  button.type = 'button';
  button.addEventListener('click', () => renderCatalog(category));
  el('market-filters').append(button);
}
renderCatalog('All');

for (let index = 0; index < 3; index += 1) {
  const field = node('div', '', 'field');
  const label = node('label', `Reporter ${index + 1} wallet`);
  const input = document.createElement('input');
  input.id = `market-publisher-${index}`;
  input.maxLength = 44;
  input.autocomplete = 'off';
  input.spellcheck = false;
  label.htmlFor = input.id;
  field.append(label, input);
  el('market-publishers').append(field);
}

const publisherFields = Array.from({ length: 3 }, (_, index) => `market-publisher-${index}`);
const isParticipant = address => typeof address === 'string' && address !== '11111111111111111111111111111111' &&
  globalThis.solanaWeb3.isAddress(address);
const publisherRoster = () => value('draft-publisher-roster').split(/[\s,]+/u).filter(Boolean);

function checkPublishers(publishers, bettors) {
  requireValue(publishers.length === 3 && publishers.every(isParticipant), 'A test wager needs three valid devnet reporter addresses.');
  requireValue(new Set([...bettors, ...publishers]).size === bettors.length + 3, 'Each reporter needs a separate wallet from the bettors and the other reporters.');
}

function readLocal(key) {
  try { return JSON.parse(localStorage.getItem(key)); }
  catch { return null; }
}

function writeLocal(key, value) {
  try {
    if (value === null) localStorage.removeItem(key);
    else localStorage.setItem(key, JSON.stringify(value));
    return true;
  } catch {
    return false;
  }
}

function updatePublisherLabel() {
  const bettors = [wallet.account?.address, value('market-opponent')];
  const count = new Set(publisherRoster().filter(address => isParticipant(address) && !bettors.includes(address))).size;
  el('draft-publisher-label').textContent = count > 3 ? 'Choose 3 wallets' : `${count} of 3 added`;
}

function fillPublishers(addresses) {
  publisherFields.forEach((id, index) => { el(id).value = addresses[index] ?? ''; });
  el('draft-publisher-roster').value = addresses.join('\n');
  updatePublisherLabel();
}

function reporterGroupAvailable(group) {
  if (!group || !boardEventOpen(boardEvent) || Date.now() >= Date.parse(group.expiresAt)) return false;
  const bettors = [wallet.account?.address, value('market-opponent')];
  return group.reporters.every(address => !bettors.includes(address));
}

function syncReporterGroup() {
  const available = reporterGroupAvailable(listedReporterGroup);
  if (selectedReporterGroup && !available) {
    selectedReporterGroup = undefined;
    fillPublishers([]);
    discardDraftReview();
  }
  const use = el('draft-use-reporter-group');
  use.hidden = !available || Boolean(selectedReporterGroup);
  if (available) use.textContent = `Use reporters from ${listedReporterGroup.label}`;
  el('remember-reporters-choice').hidden = Boolean(selectedReporterGroup);
  const message = selectedReporterGroup
    ? `Result reporters provided by ${selectedReporterGroup.label}. Both bettors agree to the three listed wallets before funding.` : '';
  if (el('draft-reporter-group-note').textContent !== message) notice('draft-reporter-group-note', message);
}

function resetReporterGroup() {
  reporterLookup?.abort();
  listedReporterGroup = undefined;
  syncReporterGroup();
}

function useReporterGroup() {
  if (!reporterGroupAvailable(listedReporterGroup)) return;
  automaticPublisherOwner = undefined;
  selectedReporterGroup = listedReporterGroup;
  fillPublishers(selectedReporterGroup.reporters);
  discardDraftReview();
  notice('draft-roster-notice');
  syncReporterGroup();
}

async function loadReporterGroup(event) {
  if (!boardEventOpen(event)) return;
  const lookup = new AbortController();
  reporterLookup = lookup;
  try {
    const response = await fetch(`${devnetReporterRosterPath}?${new URLSearchParams({ event: event.id })}`, {
      signal: AbortSignal.any([lookup.signal, AbortSignal.timeout(4_000)]),
      cache: 'no-store',
      redirect: 'error',
    });
    if (!response.ok) return;
    const group = parseDevnetReporterRoster(await response.json(), event.id);
    if (lookup.signal.aborted || boardEvent !== event || !group) return;
    listedReporterGroup = group;
    if (!publisherRoster().length && !publisherFields.some(id => value(id))) useReporterGroup();
    syncReporterGroup();
  } catch { /* Keep custom reporting available when there is no verified listing. */ }
}

el('draft-use-reporter-group').addEventListener('click', useReporterGroup);

function restoreSavedPublishers(maker) {
  if (automaticPublisherOwner && automaticPublisherOwner !== maker) {
    automaticPublisherOwner = undefined;
    fillPublishers([]);
  }
  const saved = readLocal(publishersKey);
  el('remember-publishers').checked = Boolean(maker && saved?.maker === maker);
  const customAddresses = !selectedReporterGroup && (publisherRoster().length || publisherFields.some(id => value(id)));
  if (!maker || saved?.maker !== maker || customAddresses) return;
  try {
    const bettors = [maker, value('market-opponent')].filter(Boolean);
    checkPublishers(saved.addresses, bettors);
    selectedReporterGroup = undefined;
    fillPublishers(saved.addresses);
    automaticPublisherOwner = maker;
    notice('draft-roster-notice', 'Restored your saved reporters. Confirm them before signing.');
  } catch { /* The saved list may be unusable with this invitee. */ }
}

function rememberPublishers(maker, addresses) {
  if (selectedReporterGroup) return;
  if (el('remember-publishers').checked) writeLocal(publishersKey, { maker, addresses });
  else if (readLocal(publishersKey)?.maker === maker) writeLocal(publishersKey, null);
}

function applyDraftPublishers() {
  const publishers = publisherRoster();
  const bettors = new Set([wallet.account?.address, value('market-opponent')].filter(Boolean));
  checkPublishers(publishers, [...bettors]);
  automaticPublisherOwner = undefined;
  selectedReporterGroup = undefined;
  fillPublishers(publishers);
  syncReporterGroup();
  notice('draft-roster-notice', 'Three reporters added.');
}

el('apply-draft-publishers').addEventListener('click', () => {
  try {
    applyDraftPublishers();
    discardDraftReview();
  }
  catch (error) { notice('draft-roster-notice', error.message, true); }
});

el('draft-stake-presets').addEventListener('click', event => {
  const preset = event.target.closest('button[data-stake]');
  if (!preset) return;
  const amount = BigInt(preset.dataset.stake);
  awaitingInitialStakes = false;
  discardDraftReview();
  setDraftStakes(amount, amount);
  notice('draft-notice');
});

async function copyWalletLink(id, status, message) {
  const field = el(id);
  try {
    await navigator.clipboard.writeText(field.value);
    notice(status, message);
  } catch {
    field.focus();
    field.select();
    notice(status, 'The link is selected. Copy it to share.');
  }
}

el('copy-wallet-request').addEventListener('click', () => {
  void copyWalletLink('wallet-request-link', 'wallet-request-notice', 'Wallet request copied.');
});
el('copy-wallet-reply').addEventListener('click', () => {
  if (!walletRequest || !boardEventOpen(getBoardWagerEvent(walletRequest.eventId))) {
    openWalletHandoff();
    return;
  }
  void copyWalletLink('wallet-reply-link', 'wallet-reply-notice', 'Reply copied. Send it to the person who invited you.');
});
el('connect-invitee-wallet').addEventListener('click', () => wallet.prompt());

el('request-invitee-wallet').addEventListener('click', event => void action(event.currentTarget, 'draft-notice', async () => {
  requireValue(boardEventOpen(boardEvent), 'Choose a pick that is still open for wagers.');
  const maker = connected();
  if (!maker) return;
  const requestId = crypto.randomUUID();
  const yes = stake('market-yes-stake');
  const no = stake('market-no-stake');
  const current = publisherFields.map(value);
  const publishers = !selectedReporterGroup && new Set([maker, ...current]).size === 4 && current.every(isParticipant) ? current : [];
  requireValue(writeLocal(walletRequestKey, { requestId, eventId: boardEvent.id, maker,
    yes: String(yes), no: String(no), publishers }), 'This browser could not save the request. Paste the invitee’s wallet address to continue.');
  el('wallet-request-link').value = makeWalletRequestLink(location.origin, { eventId: boardEvent.id, requestId });
  el('draft-wallet-request').hidden = false;
  await copyWalletLink('wallet-request-link', 'wallet-request-notice', 'Wallet request copied.');
}));

function updateWalletReply() {
  const address = wallet.account?.address;
  const ready = Boolean(walletRequest && boardEventOpen(getBoardWagerEvent(walletRequest.eventId)) && isParticipant(address));
  el('wallet-reply-actions').hidden = !ready;
  el('connect-invitee-wallet').textContent = ready ? 'Switch wallet' : 'Connect devnet wallet';
  if (!ready) {
    el('wallet-reply-link').value = '';
    return;
  }
  el('wallet-reply-link').value = makeWalletReplyLink(location.origin, { ...walletRequest, address });
  notice('wallet-reply-notice');
}

el('written-draft-form').addEventListener('submit', event => {
  event.preventDefault();
  void action(event.submitter, 'written-draft-notice', async () => {
    const { question } = draftFromPost(value('draft-text'));
    selectTemplate(templates.at(-1), question);
    notice('draft-notice', 'Review the question and add the source and result rule.');
  });
});

function scheduleDetails(pin) {
  return Object.entries(sourceScheduleFields).filter(([key]) => pin.schedule?.[key])
    .map(([key, label]) => [label, pin.schedule[key]]);
}

function readableTerms(document) {
  if (!document) return [];
  try {
    const { question, source, target, rule, marketSource, event, eventTermsSha256, publicQuote, format } = JSON.parse(document);
    if (format === 'foundra-aura/board-wager/v1') {
      const temperature = temperatureDisplay(event);
      return [['Question', temperature?.question ?? event.question], ...(temperature ? [['Threshold', temperature.note]] : []),
        ['Evidence source', event.sourceLabel], ['Source URL', event.sourceUrl],
        ['Pick closes UTC', event.closesAt], ['Evidence opens UTC', event.resolvesAfter], ['Capture deadline UTC', event.captureThrough],
        ['Event terms SHA-256', eventTermsSha256], ['Result rule', temperatureRuleText(event)],
        ...(publicQuote === true ? [['Quote publication', 'Publish signed test odds and stakes. The invite is shared privately.']] : [])];
    }
    const block = readBlockTerms(document);
    const blockCondition = block && blockMarketQuestion(block.minimumTransactions);
    return [['Question', question], ['Native block condition', blockCondition === question ? undefined : blockCondition],
      ['Evidence source', source], ['Observation', target],
      ...(validSourcePin(marketSource) ? [['Original rules SHA-256', marketSource.rulesSha256], ...scheduleDetails(marketSource)] : []),
      ['Result rule', rule === target ? undefined : rule]].filter(([, text]) => typeof text === 'string' && text.trim());
  } catch {
    return [];
  }
}

function termsSides(document) {
  if (!document) return yesNo;
  try {
    const terms = JSON.parse(document);
    return terms.format === 'foundra-aura/board-wager/v1' ? eventSides(terms.event) : yesNo;
  } catch {
    return yesNo;
  }
}

function reviewFields(market, quote) {
  const { yes, no } = termsSides(market.termsDocument);
  const pairs = [...readableTerms(market.termsDocument), ...pricingFields(market.termsDocument, market.yesStake, market.noStake, { yes, no }),
    ['Market', market.market], ['Terms SHA-256', hex(market.termsHash)], [`${yes} wallet`, market.yesWallet],
    [`${no} wallet`, market.noWallet], [`${yes} stake`, solText(market.yesStake)], [`${no} stake`, solText(market.noStake)],
    ...(market.payout ? [] : [['Potential winner payout', solText(market.yesStake + market.noStake)]]),
    ['Accept by slot', String(market.acceptBy)], ['Observation cutoff slot', String(market.cutoff)],
    ['Report by slot', String(market.reportBy)], ['Result reporters', market.publishers.join(' · ')]];
  if (quote) pairs.push([`${yes} wallet funding debit`, solText(market.yesStake + BigInt(quote.rent) + BigInt(quote.fee))],
    [`${no} wallet funding debit`, solText(market.noStake)],
    [`Rent deposit paid by ${yes}`, solText(quote.rent)], [`Funding fee paid by ${yes}`, solText(quote.fee)]);
  return pairs;
}

function reviewEssentials(market, quote, maker) {
  const sides = termsSides(market.termsDocument);
  const question = readableTerms(market.termsDocument).find(([label]) => label === 'Question');
  const yourStake = maker ? market.yesStake : market.noStake;
  const theirStake = maker ? market.noStake : market.yesStake;
  const debit = maker && quote ? yourStake + BigInt(quote.rent) + BigInt(quote.fee) : yourStake;
  return [
    ...(question && !maker ? [question] : []),
    ['Your side', maker ? sides.yes : sides.no],
    ['Your stake', solText(yourStake)],
    ['Their stake', solText(theirStake)],
    ['Winner receives', solText(market.yesStake + market.noStake)],
    ...(maker && quote ? [['Rent and fee', solText(BigInt(quote.rent) + BigInt(quote.fee))]] : []),
    ...(quote ? [['You fund in test SOL', solText(debit)]] : []),
    ...(!maker ? [['Wallet required', market.noWallet]] : []),
  ];
}

function pricingFields(document, yes, no, sides) {
  const pricing = readWagerPricing(document, yes, no);
  const pairs = [['Wager moneyline', oddsText(yes, no, sides)]];
  if (pricing?.line) pairs.push(['Published moneyline at review', publishedText(pricing.line, sides) + ' · ' + publishedKind(pricing.line)],
    ['Quote retrieved at', pricing.line.observedAt],
    ['Odds agreement', pricing.mode === 'override' ? 'Proposed deviation. Both wallets must accept it.' : 'Published stake split.']);
  else if (pricing) pairs.push(['Odds agreement', 'Custom odds. Both wallets must accept them.']);
  return pairs;
}

el('market-form').addEventListener('input', event => {
  awaitingInitialStakes = false;
  discardDraftReview();
  if (event.target.id === 'market-target' && template?.id === 'block') {
    el('market-question').value = previewBlockQuestion(value('market-target'));
  }
  if (event.target.id === 'draft-publisher-roster') {
    automaticPublisherOwner = undefined;
    selectedReporterGroup = undefined;
    notice('draft-roster-notice');
    const publishers = publisherRoster();
    publisherFields.forEach((id, index) => { el(id).value = publishers[index] ?? ''; });
    if (publishers.length === 3 && publishers.every(isParticipant)) {
      try { applyDraftPublishers(); }
      catch (error) { notice('draft-roster-notice', error.message, true); }
    }
  } else if (publisherFields.includes(event.target.id)) {
    automaticPublisherOwner = undefined;
    selectedReporterGroup = undefined;
    el('draft-publisher-roster').value = publisherFields.map(value).filter(Boolean).join('\n');
    notice('draft-roster-notice');
  }
  if (event.target.id === 'market-opponent') requestMaker = undefined;
  syncReporterGroup();
  updatePublisherLabel();
  if (['market-yes-stake', 'market-no-stake'].includes(event.target.id)) updateDraftPayoff();
});
el('match-stakes').addEventListener('click', event => void action(event.currentTarget, 'draft-notice', async () => {
  const result = matchStakeCaps(...['match-payout', 'market-yes-stake', 'market-no-stake']
    .map(id => BigInt(solToLamports(value(id)))));
  requireValue(result, 'These stake limits cannot fund the requested payout.');
  awaitingInitialStakes = false;
  discardDraftReview();
  setDraftStakes(result.yes, result.no);
  const sides = eventSides(boardEvent);
  notice('draft-notice', `Quoted ${solText(result.yes)} for ${sides.yes} and ${solText(result.no)} for ${sides.no}. Review both stakes before signing.`);
}));
el('market-form').addEventListener('submit', event => {
  event.preventDefault();
  void action(event.submitter, 'draft-notice', async () => {
    syncReporterGroup();
    awaitingInitialStakes = false;
    discardDraftReview();
    const revision = draftRevision;
    requireValue(value('market-yes-stake') && value('market-no-stake'), 'Enter both stakes to propose odds.');
    const yesStake = stake('market-yes-stake');
    const noStake = stake('market-no-stake');
    const pricing = wagerPricing(undefined, undefined, yesStake, noStake);
    requireValue(!boardEvent || boardEventOpen(boardEvent), 'This pick is too close to its deadline or already closed.');
    if (PROOF_MARKET_PROGRAM && !wallet.account) {
      reviewOnConnect = revision;
      wallet.prompt();
      return;
    }
    const publicQuote = Boolean(boardEvent && el('publish-board-quote').checked);
    const termsDocument = boardEvent ? await makeBoardWagerTerms(boardEvent, { publicQuote }) :
      marketTerms(template, value('market-question'), value('market-target'), undefined, undefined, pricing);
    if (revision !== draftRevision) return;
    el('market-document').textContent = termsDocument;
    const sides = eventSides(boardEvent);
    details(el('market-commitments'), [...readableTerms(termsDocument), ...pricingFields(termsDocument, yesStake, noStake, sides),
      ...(liveChallenge ? [['Accept by slot', String(liveChallenge.acceptBy)], ['Observation cutoff slot', String(liveChallenge.cutoff)],
        ['Report by slot', String(liveChallenge.reportBy)]] : []),
      [`${sides.yes} stake`, solText(yesStake)], [`${sides.no} stake`, solText(noStake)]]);
    el('offer-essentials').replaceChildren();
    el('sign-offer').hidden = true;
    if (!PROOF_MARKET_PROGRAM) {
      el('market-review').hidden = false;
      notice('draft-notice', 'Draft only. The v3 devnet rollout is pending.');
      return;
    }
    const yesWallet = wallet.account?.address;
    requireValue(yesWallet && (!requestMaker || requestMaker === yesWallet),
      'Connect the wallet that created the request, or enter the invitee address manually.');
    const noWallet = value('market-opponent');
    if (!isParticipant(noWallet) || noWallet === yesWallet) el('market-opponent').focus();
    requireValue(isParticipant(noWallet) && noWallet !== yesWallet, 'Enter a valid Solana address for your invitee’s separate wallet.');
    const publishers = publisherFields.map(value);
    const roster = publisherRoster();
    try {
      requireValue(roster.length === 3 && roster.every((address, index) => address === publishers[index]),
        'Enter three reporter wallet addresses, or edit the addresses individually.');
      checkPublishers(publishers, [yesWallet, noWallet]);
    } catch (error) {
      el('draft-publisher-settings').open = true;
      el('draft-publisher-roster').focus();
      throw error;
    }
    rememberPublishers(yesWallet, publishers);
    notice('draft-notice', 'Checking the exact stakes, rent, and fee on devnet…');
    const invite = await chain.makeInvite({ termsDocument, yesWallet, noWallet, publishers, yesStake, noStake,
      challengeId: liveChallenge?.id,
      acceptSlots: value('market-accept'), observeSlots: value('market-observe'), reportSlots: value('market-report') });
    const market = await chain.review(invite);
    const quote = await chain.quote(market);
    // Discard a quote obtained while the user was editing the offer.
    if (revision !== draftRevision || wallet.account?.address !== yesWallet) return;
    outgoing = { invite, market, quote, publicQuote, reporterGroup: selectedReporterGroup };
    details(el('offer-essentials'), [...reviewEssentials(market, quote, true),
      ...(selectedReporterGroup ? [['Reporter group', selectedReporterGroup.label]] : [])]);
    details(el('market-commitments'), reviewFields(market, quote));
    el('market-review').hidden = false;
    el('sign-offer').textContent = 'Agree and sign invite';
    el('sign-offer').hidden = false;
    notice('draft-notice');
    el('market-review-title').focus();
  });
});

el('sign-offer').addEventListener('click', event => void action(event.currentTarget, 'draft-notice', async () => {
  const review = outgoing;
  requireValue(review, 'Review the exact terms again.');
  if (wallet.account?.address !== review.market.yesWallet) {
    notice('draft-notice', 'Connect the Yes wallet from the reviewed market.');
    wallet.prompt();
    return;
  }
  const approval = await chain.approve(review.market, review.quote, (transaction, payer) => {
    requireValue(outgoing === review, 'Review and agree to the current odds before signing.');
    requireValue(!review.reporterGroup || reporterGroupAvailable(review.reporterGroup), 'The listed reporters are no longer available for a new invite. Review the reporter wallets again.');
    return wallet.sign(transaction, payer);
  }, true);
  if (outgoing !== review) return;
  el('outgoing-invite').value = shareMarketInvite(location.href, review.invite, approval);
  el('sign-offer').textContent = 'Agree and sign a fresh invite';
  el('share-invite').hidden = typeof navigator.share !== 'function';
  el('share-offer').hidden = false;
  notice('draft-notice', 'Invite signed. Share it while the transaction is still fresh.');
  if (!review.publicQuote) return;
  notice('draft-notice', 'Invite signed. Checking your quote for the public board…');
  let published = false;
  try { published = await publishOfferQuote(review.invite, approval); }
  catch { /* The verified private link remains available when publishing is uncertain. */ }
  if (outgoing === review) notice('draft-notice', published
    ? 'Signed test odds published. Your private invite is ready to share.'
    : 'Invite signed. Quote publication could not be confirmed. Your private invite is ready to share.', !published);
}));

function resetInvite() {
  incoming = undefined;
  fundedInvite = undefined;
  el('funding-links').hidden = true;
  el('invite-review').hidden = true;
  notice('invite-notice');
  return ++inviteRevision;
}

function updateAcceptButton() {
  const account = wallet.account?.address;
  const market = incoming?.market;
  el('accept-market').textContent = !account ? 'Connect devnet wallet' :
    market && account === market.noWallet ? `Agree and fund ${solText(market.noStake).replace(/ SOL$/, '')} test SOL` : 'Switch wallet';
}

async function showInvite(link, linked = false) {
  const revision = resetInvite();
  notice('invite-notice', 'Checking the signature and funding window on devnet…');
  try {
    const { invite, approval } = readMarketInvite(link);
    const market = await chain.review(invite);
    const { status, message } = await chain.inspectOffer(market, approval);
    if (revision !== inviteRevision) return;
    const ready = status === 'ready';
    if (ready) incoming = { market, approval, link };
    if (status === 'funded') showFundingLinks(market);
    details(el('invite-essentials'), reviewEssentials(market, ready ? approval.quote : undefined, false));
    details(el('invite-commitments'), reviewFields(market, ready ? approval.quote : undefined));
    el('accept-market').hidden = !ready;
    el('invite-document').textContent = market.termsDocument;
    updateAcceptButton();
    el('invite-review').hidden = false;
    notice('invite-notice', message ?? 'Invite verified. Review the stakes and evidence rules before signing.');
    if (!linked || document.activeElement === document.body || el('invite').contains(document.activeElement)) {
      el('invite-review-title').focus({ preventScroll: linked });
    }
  } catch (error) {
    if (revision === inviteRevision) throw error;
  }
}

function showFundingLinks(market, signature) {
  fundedInvite = market;
  const transaction = el('funding-transaction');
  transaction.hidden = !signature;
  if (signature) transaction.href = `https://explorer.solana.com/tx/${signature}?cluster=devnet`;
  else transaction.removeAttribute('href');
  el('funding-links').hidden = false;
}

el('incoming-invite').addEventListener('input', resetInvite);
el('invite-paste-toggle').addEventListener('click', () => {
  el('invite-form').hidden = false;
  el('invite-paste-toggle').hidden = true;
  el('incoming-invite').focus();
  el('incoming-invite').select();
});
el('invite-form').addEventListener('submit', event => {
  event.preventDefault();
  void action(event.submitter, 'invite-notice', () => showInvite(value('incoming-invite')));
});
el('accept-market').addEventListener('click', event => void action(event.currentTarget, 'invite-notice', async () => {
  const reviewed = incoming;
  requireValue(reviewed && value('incoming-invite') === reviewed.link, 'Review the current invite first.');
  if (wallet.account?.address !== reviewed.market.noWallet) {
    notice('invite-notice', `Connect the designated No wallet (${reviewed.market.noWallet}).`);
    wallet.prompt();
    return;
  }
  const id = await chain.fund(reviewed.market, reviewed.approval, (transaction, payer) => {
    requireValue(incoming === reviewed, 'The invite changed. Review the current link before signing.');
    return wallet.sign(transaction, payer);
  }, true);
  if (incoming !== reviewed) return;
  resetInvite();
  showFundingLinks(reviewed.market, id);
  notice('invite-notice', 'Funding submitted. Follow settlement to see when the market finalizes.');
}));

el('copy-terms').addEventListener('click', event => void action(event.currentTarget, 'draft-notice', async () => {
  await navigator.clipboard.writeText(el('market-document').textContent);
  notice('draft-notice', 'Terms copied.');
}));
el('copy-offer').addEventListener('click', event => void action(event.currentTarget, 'draft-notice', async () => {
  const link = el('outgoing-invite');
  try {
    await navigator.clipboard.writeText(link.value);
    notice('draft-notice', 'Invite copied.');
  } catch {
    link.focus();
    link.select();
    notice('draft-notice', 'The invite link is selected. Copy it to share.');
  }
}));
el('share-invite').addEventListener('click', event => void action(event.currentTarget, 'draft-notice', async () => {
  try {
    await navigator.share({ title: 'Foundra Aura market invite', url: value('outgoing-invite') });
  } catch (error) {
    if (error.name !== 'AbortError') throw new Error('Use Copy invite to share the link.');
  }
}));
el('funding-record').addEventListener('click', () => {
  if (!fundedInvite) return;
  const { market, termsDocument } = fundedInvite;
  selectAuditMarket(market, { terms: new TextEncoder().encode(termsDocument), awaitingFunding: true });
  startWatch(market, Date.now() + 90_000);
});

async function fileBytes(id, limit = 32 * 1024) {
  const file = el(id).files[0];
  if (!file) return undefined;
  requireValue(file.size <= limit, 'This proof file exceeds its size limit.');
  return new Uint8Array(await file.arrayBuffer());
}

function setBoardAudit(board, market) {
  const share = el('share-event-settlement');
  const guidance = el('board-report-guidance');
  const report = el('report-outcome');
  share.hidden = guidance.hidden = !board;
  report.disabled = Boolean(board);
  if (!board) {
    share.removeAttribute('href');
    return;
  }
  const link = new URL('/markets/', location.origin);
  link.searchParams.set('market', market);
  link.searchParams.set('event', board.event.id);
  if (board.publicQuote) link.searchParams.set('quote', 'public');
  link.hash = 'verify';
  share.href = link.href;
  guidance.textContent = 'Replay the locked source to fill the verdict. Two named reporters must sign matching reports on devnet.';
}

el('share-event-settlement').addEventListener('click', event => {
  if (event.metaKey || event.ctrlKey || event.shiftKey || event.altKey) return;
  event.preventDefault();
  const url = event.currentTarget.href;
  void (async () => {
    try {
      if (navigator.share) await navigator.share({ title: 'Aura devnet event settlement', url });
      else {
        await navigator.clipboard.writeText(url);
        notice('audit-notice', 'Settlement link copied.');
      }
    } catch (error) {
      if (error.name !== 'AbortError') location.assign(url);
    }
  })();
});

async function checkProofFiles() {
  const revision = ++checkRevision;
  const snapshot = settlement;
  proofFiles = undefined;
  el('download-proof').disabled = true;
  if (!snapshot) return;
  const [uploadedTerms, uploadedEvidence] = await Promise.all([fileBytes('terms-file'), fileBytes('evidence-file', archiveLimit)]);
  const terms = uploadedTerms ?? suppliedDocuments?.terms;
  const evidence = uploadedEvidence ?? suppliedDocuments?.evidence;
  const checks = await documentChecks(snapshot.record, terms, evidence);
  const board = checks.terms === 'matched' && await readBoardWagerTerms(terms);
  let replay;
  let replayError;
  if (board && evidence && (checks.evidence === 'matched' || snapshot.record.status === 'funded')) {
    try {
      replay = await replayBoardWagerEvidence(board, evidence);
      requireValue(checks.evidence !== 'matched' || replay.verdict === snapshot.record.quorum?.outcome,
        'The publisher verdict differs from the official replay.');
    } catch (error) {
      replayError = error.message;
    }
  }
  if (revision !== checkRevision || snapshot !== settlement) return;
  setBoardAudit(board, snapshot.market);
  if (replay && !replayError) el('report-outcome').value = replay.verdict;
  const block = checks.terms === 'matched' && readBlockTerms(terms);
  el('fetch-market-evidence').hidden = !block && !board;
  el('fetch-market-evidence').textContent = board ? 'Replay official archive' : 'Read finalized block evidence';
  el('save-market-evidence').hidden = checks.terms !== 'matched' || sourceEvidence?.market !== snapshot.market;
  el('proof-status').textContent = replayError || (checks.complete ?
    (replay ? `Official replay matched the finalized verdict. ${replay.displayValue}.` :
      'The settlement amounts and document hashes match the finalized market account.') :
    (replay ? `Official replay ${replay.verdict.toUpperCase()} · ${replay.displayValue}.` :
      `Terms: ${checks.terms}. Evidence: ${checks.evidence}.`));
  if (checks.complete && !replayError) {
    proofFiles = { terms, evidence: checks.evidence === 'matched' ? evidence : undefined };
    el('download-proof').disabled = false;
  }
}

async function showRecord(snapshot) {
  if (snapshot.market !== value('audit-market')) return;
  if (settlement?.market === snapshot.market && settlement.finalizedSlot > snapshot.finalizedSlot) return;
  settlement = snapshot;
  const record = snapshot.record;
  el('audit-market-summary').hidden = false;
  el('audit-result').textContent = record.status.replaceAll('-', ' ');
  const settlementLabel = record.status.startsWith('refunded-') ? 'refund' : 'payout';
  details(el('audit-market-data'), [...reviewFields(record), ['Finalized RPC slot', String(snapshot.finalizedSlot)],
    ...(record.payout ? [[`Yes ${settlementLabel}`, solText(record.payout.yesAmount)],
      [`No ${settlementLabel}`, solText(record.payout.noAmount)]] : []),
    ...record.reports.map(report => [report.publisher, `${report.outcome} at slot ${report.slot} · ${hex(report.evidenceHash)}`]),
    ...(record.quorum ? [['Matched evidence SHA-256', hex(record.quorum.evidenceHash)]] : []),
  ]);
  el('publish-report').hidden = record.status !== 'funded' || !record.publishers.includes(wallet.account?.address);
  el('close-market').hidden = record.status !== 'funded';
  await checkProofFiles();
}

async function inspect() {
  const key = value('audit-market');
  settlement = undefined;
  el('audit-market-summary').hidden = true;
  el('proof-status').textContent = '';
  await showRecord(await chain.exportRecord(key));
}

function stopWatch(message = '', error = false) {
  watchRevision += 1;
  watchedMarket = undefined;
  clearTimeout(watchTimer);
  el('watch-market').textContent = 'Follow market';
  el('watch-market').setAttribute('aria-pressed', 'false');
  notice('watch-notice', message, error);
}

async function followRecord(key, revision, fundingDeadline) {
  try {
    const snapshot = await chain.exportRecord(key, { allowMissing: Boolean(fundingDeadline) });
    if (revision !== watchRevision || key !== value('audit-market')) return;
    if (!snapshot) {
      if (Date.now() >= fundingDeadline) {
        stopWatch('Funding has not finalized. Check the funding transaction or follow again.');
        return;
      }
      notice('watch-notice', 'Waiting for funding to finalize on devnet…');
      watchTimer = setTimeout(() => void followRecord(key, revision, fundingDeadline), 4_000);
      return;
    }
    if (suppliedDocuments?.awaitingFunding) suppliedDocuments.awaitingFunding = false;
    await showRecord(snapshot);
    if (revision !== watchRevision) return;
    if (snapshot.record.status !== 'funded') {
      stopWatch(`Finalized settlement found at slot ${snapshot.record.finalSlot}.`);
      return;
    }
    const progress = `${snapshot.record.reports.length} of 3 publisher reports at finalized slot ${snapshot.finalizedSlot}.`;
    notice('watch-notice', BigInt(snapshot.finalizedSlot) >= snapshot.record.reportBy
      ? `Following · ${progress} A wallet can now sign the close.` : `Following · ${progress}`);
    watchTimer = setTimeout(() => void followRecord(key, revision), 15_000);
  } catch (error) {
    if (revision === watchRevision) stopWatch(`Could not follow the market. ${error.message}`, true);
  }
}

function startWatch(key, fundingDeadline) {
  watchedMarket = key;
  el('watch-market').textContent = 'Stop following';
  el('watch-market').setAttribute('aria-pressed', 'true');
  notice('watch-notice', 'Reading the finalized market account…');
  void followRecord(key, ++watchRevision, fundingDeadline);
}

el('watch-market').addEventListener('click', () => {
  if (watchedMarket) {
    stopWatch('Stopped following.');
    return;
  }
  const key = value('audit-market');
  if (!key) {
    notice('watch-notice', 'Enter a devnet market address.', true);
    el('audit-market').focus();
    return;
  }
  startWatch(key, suppliedDocuments?.awaitingFunding ? Date.now() + 90_000 : undefined);
});

el('audit-form').addEventListener('submit', event => {
  event.preventDefault();
  void action(event.submitter, 'audit-notice', inspect);
});
el('audit-market').addEventListener('input', () => {
  stopWatch();
  notice('audit-notice');
  settlement = undefined;
  proofFiles = undefined;
  suppliedDocuments = undefined;
  sourceEvidence = undefined;
  setBoardAudit(null);
  el('terms-file').value = '';
  el('evidence-file').value = '';
  el('audit-market-summary').hidden = true;
});
for (const id of ['terms-file', 'evidence-file']) {
  el(id).addEventListener('change', () => void checkProofFiles().catch(error => notice('audit-notice', error.message, true)));
}

function selectAuditMarket(market, documents) {
  el('audit-market').value = market;
  el('audit-market').dispatchEvent(new Event('input'));
  suppliedDocuments = documents;
}

async function inspectBundle(market, documents) {
  selectAuditMarket(market, documents);
  await inspect();
}

el('load-proof-example').addEventListener('click', event => void action(event.currentTarget, 'audit-notice', async () => {
  const response = await fetch('/markets/example.json', { signal: AbortSignal.timeout(8000) });
  requireValue(response.ok, 'The example bundle is unavailable.');
  const example = await response.json();
  requireValue(example.program === PROOF_MARKET_PROGRAM, 'The example uses a different program.');
  const encoder = new TextEncoder();
  await inspectBundle(example.market, { terms: encoder.encode(example.terms), evidence: encoder.encode(example.evidence) });
  const observation = await chain.replayBlockExample(settlement.record, example.terms, example.evidence);
  notice('audit-notice', `Source replay matched. Finalized block ${observation.slot} contained ${observation.count} transactions.`);
}));

el('load-proof-bundle').addEventListener('click', event => void action(event.currentTarget, 'audit-notice', async () => {
  const file = el('proof-bundle').files[0];
  requireValue(file && file.size <= maxProofBundle, 'Choose a proof bundle within the capture size limit.');
  const proof = JSON.parse(await file.text());
  requireValue(proof?.format === 'foundra-aura/audit/v1' && proof.program === PROOF_MARKET_PROGRAM,
    'This proof uses a different Aura program or format.');
  const decode = raw => Uint8Array.from(atob(raw), char => char.charCodeAt(0));
  await inspectBundle(proof.market, { terms: decode(proof.terms), evidence: proof.evidence ? decode(proof.evidence) : undefined });
}));

async function readBoardArchive(board) {
  requireValue(Date.now() >= Date.parse(board.event.resolvesAfter), 'The official evidence window has not opened yet.');
  const path = '/api/aura-upcoming-evidence?' + new URLSearchParams({ id: board.event.id });
  const response = await fetch(path, { credentials: 'omit', redirect: 'error', signal: AbortSignal.timeout(10_000) });
  if (response.status === 404) {
    throw new Error(Date.now() > Date.parse(board.event.captureThrough) ?
      'The window ended without a usable archive. Follow the market for its no-quorum refund after the report slot.' :
      'The official archive is still pending. Check again after a capture is published.');
  }
  requireValue(response.ok, 'The official archive could not be read.');
  const document = await readUpcomingBytes(response, archiveLimit);
  return { ...(await replayBoardWagerEvidence(board, document)), document };
}

el('fetch-market-evidence').addEventListener('click', event => void action(event.currentTarget, 'audit-notice', async () => {
  const snapshot = settlement;
  const revision = checkRevision;
  const terms = await fileBytes('terms-file') ?? suppliedDocuments?.terms;
  requireValue(snapshot && (await documentChecks(snapshot.record, terms)).terms === 'matched', 'Provide the exact committed terms for this market.');
  const board = await readBoardWagerTerms(terms);
  const result = board ? await readBoardArchive(board) : await chain.observeFinalizedBlock(snapshot.record, terms);
  if (settlement?.market !== snapshot.market || revision !== checkRevision) return;
  sourceEvidence = { market: snapshot.market, ...result };
  el('evidence-file').value = '';
  el('report-outcome').value = result.verdict;
  suppliedDocuments = { terms, evidence: board ? result.document : new TextEncoder().encode(result.document) };
  await checkProofFiles();
  const outcome = result.verdict.toUpperCase();
  notice('audit-notice', board ? `Official replay ${outcome} · ${result.displayValue}` :
    `Finalized block ${result.slot} contained ${result.count} transactions. Verdict ${outcome}.`);
}));

function downloadJson(contents, filename) {
  const url = URL.createObjectURL(new Blob([contents], { type: 'application/json' }));
  const link = document.createElement('a');
  link.href = url;
  link.download = filename;
  link.click();
  setTimeout(() => URL.revokeObjectURL(url), 1000);
}

el('save-market-evidence').addEventListener('click', () => {
  if (!sourceEvidence || sourceEvidence.market !== settlement?.market) return;
  downloadJson(sourceEvidence.document, 'aura-source-' + sourceEvidence.evidenceSha256 + '.json');
});

el('publish-proof').addEventListener('click', event => void action(event.currentTarget, 'audit-notice', async () => {
  const payer = connected();
  if (!payer) return;
  const market = settlement?.market;
  requireValue(market, 'Read a finalized record first.');
  const snapshot = settlement;
  const revision = checkRevision;
  const terms = await fileBytes('terms-file') ?? suppliedDocuments?.terms;
  const board = await readBoardWagerTerms(terms) ?? await readBoardWagerTerms(suppliedDocuments?.terms);
  const uploaded = await fileBytes('evidence-file', archiveLimit);
  const usesSource = !uploaded && sourceEvidence?.market === market;
  const evidence = uploaded ?? (usesSource ? suppliedDocuments?.evidence : undefined);
  requireValue(evidence, 'Choose the exact evidence file.');
  if (board) requireValue((await documentChecks(snapshot.record, terms)).terms === 'matched', 'The board terms do not match this market.');
  const outcome = board ? (await replayBoardWagerEvidence(board, evidence)).verdict : value('report-outcome');
  requireValue(!usesSource || outcome === sourceEvidence.verdict, 'Use the verdict recorded in the fetched source evidence.');
  const signature = await chain.report(market, payer, outcome, evidence, (transaction, signer) => {
    requireValue(market === value('audit-market') && revision === checkRevision, 'The market or proof files changed. Review the report again.');
    return wallet.sign(transaction, signer);
  }, board ? terms : undefined);
  notice('audit-notice', `Report submitted. Refresh the record after finalization. Transaction ${signature}`);
}));
el('close-market').addEventListener('click', event => void action(event.currentTarget, 'audit-notice', async () => {
  const payer = connected();
  if (!payer) return;
  requireValue(settlement?.market, 'Read a finalized record first.');
  const signature = await chain.close(settlement.market, payer, wallet.sign);
  notice('audit-notice', `Close submitted. Refresh the record after finalization. Transaction ${signature}`);
}));
el('download-proof').addEventListener('click', () => {
  if (!proofFiles || !settlement) return;
  const output = { format: 'foundra-aura/audit/v1', program: settlement.program, market: settlement.market,
    finalizedSlot: settlement.finalizedSlot, account: settlement.account,
    terms: toBase64(proofFiles.terms), evidence: proofFiles.evidence ? toBase64(proofFiles.evidence) : null };
  downloadJson(JSON.stringify(output, null, 2), `aura-proof-${settlement.market}.json`);
});

function openLinkedInvite() {
  const linked = new URLSearchParams(location.hash.slice(1)).has('invite');
  el('invite-form').hidden = linked;
  el('invite-paste-toggle').hidden = !linked;
  if (!linked) return;
  const link = location.href;
  el('incoming-invite').value = link;
  el('invite').scrollIntoView({ block: 'start' });
  void showInvite(link, true).catch(error => {
    if (location.href !== link) return;
    el('invite-form').hidden = false;
    el('invite-paste-toggle').hidden = true;
    notice('invite-notice', error.message, true);
  });
}

function applyWalletReply(link, event) {
  selectBoardEvent(event);
  const saved = readLocal(walletRequestKey);
  if (saved?.requestId !== link.requestId || saved.eventId !== event.id ||
      !isParticipant(saved.maker) || !isParticipant(link.address) || saved.maker === link.address ||
      (saved.invitee && saved.invitee !== link.address)) {
    notice('draft-notice', 'Open the reply on the device that created the request, or paste the invitee’s wallet below.', true);
    return;
  }
  if (!boardEventOpen(event)) {
    notice('draft-notice', 'This pick is closed. Choose an open pick to start a new invite.', true);
    return;
  }
  try {
    requireValue([saved.yes, saved.no].every(stake => typeof stake === 'string' && /^[1-9][0-9]{0,19}$/.test(stake)),
      'The saved stake amounts are unavailable. Enter the invitee address manually.');
    const yes = BigInt(saved.yes);
    const no = BigInt(saved.no);
    requireValue(yes + no <= (1n << 64n) - 1n, 'The saved stakes exceed the supported range.');
    requireValue(writeLocal(walletRequestKey, { ...saved, invitee: link.address }),
      'This browser could not restore the request. Enter the invitee address manually.');
    awaitingInitialStakes = false;
    discardDraftReview();
    requestMaker = saved.maker;
    el('market-opponent').value = link.address;
    setDraftStakes(yes, no);
    if (!publisherRoster().length && Array.isArray(saved.publishers) && saved.publishers.length === 3 &&
        saved.publishers.every(isParticipant) && new Set([saved.maker, link.address, ...saved.publishers]).size === 5) {
      fillPublishers(saved.publishers);
    }
    updatePublisherLabel();
    syncReporterGroup();
    const ticket = new URL(location.href);
    ticket.hash = 'create';
    history.replaceState(history.state, '', ticket);
    el('create').scrollIntoView({ block: 'start' });
    notice('draft-notice', 'Invitee added. Review the stakes and result reporters before signing.');
  } catch (error) {
    notice('draft-notice', error.message, true);
  }
}

function openWalletHandoff() {
  const link = readWalletRequestLink(location.href, location.origin);
  walletRequest = link?.kind === 'request' ? link : undefined;
  el('wallet-address').hidden = !walletRequest;
  document.body.classList.toggle('wallet-address-mode', Boolean(walletRequest));
  if (!link) {
    if (template) el('create').hidden = false;
    return false;
  }
  const event = getBoardWagerEvent(link.eventId);
  if (walletRequest) {
    el('create').hidden = true;
    const requestOpen = boardEventOpen(event);
    el('connect-invitee-wallet').hidden = !requestOpen;
    el('wallet-reply-event').textContent = event ? temperatureDisplay(event)?.question ?? event.question : '';
    el('wallet-reply-event').hidden = !event;
    if (requestOpen) updateWalletReply();
    else {
      el('wallet-reply-actions').hidden = true;
      notice('wallet-reply-notice', 'This request is for a pick that is no longer open.', true);
    }
    el('wallet-address').scrollIntoView({ block: 'start' });
  } else if (event) applyWalletReply(link, event);
  return true;
}

function openDefaultDraft() {
  if (template || !['#catalog', '#create'].includes(location.hash)) return;
  const event = openDraftEvents.find(item => boardEventOpen(item));
  if (event) selectBoardEvent(event);
}

window.addEventListener('hashchange', () => {
  openLinkedInvite();
  if (!openWalletHandoff()) openDefaultDraft();
});
openLinkedInvite();

const pageParams = new URL(location.href).searchParams;
const linkedMarket = pageParams.get('market');
const eventId = pageParams.get('event');
const linkedEvent = getBoardWagerEvent(eventId);
if (linkedMarket && /^[1-9A-HJ-NP-Za-km-z]{32,44}$/.test(linkedMarket)) {
  if (linkedEvent) {
    const draft = await makeBoardWagerTerms(linkedEvent, { publicQuote: pageParams.get('quote') === 'public' });
    selectAuditMarket(linkedMarket, { terms: new TextEncoder().encode(draft) });
  } else selectAuditMarket(linkedMarket);
  el('audit-form').requestSubmit(el('audit-form').querySelector('button[type="submit"]'));
} else if (linkedEvent && !new URLSearchParams(location.hash.slice(1)).has('invite')) {
  if (location.hash === '#catalog' || !location.hash) {
    const ticket = new URL(location.href);
    ticket.hash = 'create';
    history.replaceState(history.state, '', ticket);
  }
  if (!openWalletHandoff()) selectBoardEvent(linkedEvent);
} else if (!openWalletHandoff()) openDefaultDraft();
watchOfferQuotes(showDraftQuote, () => Boolean(boardEvent && !el('create').hidden && !el('create').closest('[data-board-view]').hidden));
