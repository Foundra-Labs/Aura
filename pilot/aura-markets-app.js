import { createWalletAccess } from '../direct/direct-wallet.js';
import { hex, requireValue, solText, solToLamports, toBase64 } from '../direct/direct-wire.js';
import { createMarketChain, documentChecks, readMarketInvite, shareMarketInvite } from './aura-market-chain.js';
import { hashAuraDocument } from './aura-proof-market-codec.mjs';
import { blockMarketQuestion, draftFromPost, marketTerms, parseXPostId, previewBlockQuestion, readBlockTerms, templates } from './aura-market-catalog.js';
import { mountLiveChallenges } from './aura-live-challenges-ui.js';
import { PROOF_MARKET_BINARY_SHA256, PROOF_MARKET_PROGRAM } from './aura-market-deployment.js';
import { sameVenueTerms, sourceIdValid, sourceNames, validSourcePin, venueSchedule, venueScheduleFields } from './market-source-pin.js';
import { matchStakeCaps } from './aura-stake-match.js';
import { americanOdds, publishedLine, readWagerPricing, splitMoneyline, wagerPricing } from './aura-moneyline.js';

const el = id => document.getElementById(id);
const value = id => el(id).value.trim();
const chain = createMarketChain(PROOF_MARKET_PROGRAM, undefined, PROOF_MARKET_BINARY_SHA256);
let template;
let xPost;
let marketSource;
let line;
let liveChallenge;
let draftRevision = 0;
let outgoing;
let incoming;
let fundedInvite;
let inviteReference;
const referenceRequests = new Map();
let inviteRevision = 0;
let settlement;
let proofFiles;
let suppliedDocuments;
let sourceEvidence;
let checkRevision = 0;
let watchedMarket;
let watchTimer;
let watchRevision = 0;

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
  el('publish-report').hidden = settlement?.record.status !== 'funded' ||
    !settlement.record.publishers.includes(wallet.account?.address);
  updateAcceptButton();
});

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
  outgoing = undefined;
  el('offer-odds-agreed').checked = false;
  el('market-review').hidden = true;
  el('share-offer').hidden = true;
  el('offer-refresh-line').hidden = true;
  notice('offer-live-moneyline');
}

const solInput = amount => solText(amount).replace(/ SOL$/, '');
const stake = id => BigInt(solToLamports(value(id)));
const oddsText = (yes, no) => 'Yes ' + americanOdds(yes, no) + ' / No ' + americanOdds(no, yes);
const publishedText = quote => oddsText(BigInt(quote.yesBps), BigInt(10000 - quote.yesBps)) +
  ` (${(quote.yesBps / 100).toFixed(2)}% Yes)`;
const publishedKind = quote => quote.kind === 'last-trade' ? 'last trade' : 'published indication';

function updateDraftOdds() {
  const linked = Boolean(marketSource);
  const custom = !linked || el('market-alternate-odds').checked;
  el('market-match-stakes').hidden = !custom;
  el('market-pot').disabled = custom;
  el('market-alternate-odds').disabled = !line;
  for (const id of ['market-yes-stake', 'market-no-stake']) el(id).readOnly = !custom;
  el('market-moneyline').textContent = line
    ? `${sourceNames[marketSource.source]} ${publishedKind(line)} · ${publishedText(line)} · ${new Date(line.observedAt).toLocaleTimeString()}`
    : linked ? 'The venue has no usable published moneyline for this market.' : 'Link an exact venue market to use its published odds, or enter both stakes to propose custom odds.';
  if (!custom) {
    let split;
    try { split = line && splitMoneyline(stake('market-pot'), line.yesBps); } catch { /* The total input is still being edited. */ }
    el('market-yes-stake').value = split ? solInput(split.yes) : '';
    el('market-no-stake').value = split ? solInput(split.no) : '';
  }
  updateDraftPayoff();
}

function updateDraftPayoff() {
  const summary = el('market-payoff');
  try {
    const yes = stake('market-yes-stake');
    const no = stake('market-no-stake');
    requireValue(yes + no <= (1n << 64n) - 1n, 'Wager total is outside the supported range.');
    el('market-winner-payout').textContent = solText(yes + no);
    el('market-yes-profit').textContent = '+' + solText(no);
    el('market-no-profit').textContent = '+' + solText(yes);
    summary.hidden = false;
  } catch {
    summary.hidden = true;
  }
}

function selectTemplate(selected, post, source, published) {
  template = selected;
  xPost = post;
  marketSource = source;
  line = published;
  liveChallenge = undefined;
  el('challenge-deadlines').hidden = true;
  el('relative-deadlines').hidden = false;
  const nativeBlock = selected.id === 'block' && !source;
  discardDraftReview();
  el('create').hidden = false;
  el('market-question').value = source || nativeBlock ? selected.question : post?.question ?? selected.question;
  el('market-question').readOnly = Boolean(source) || nativeBlock;
  el('market-target').readOnly = Boolean(source);
  el('market-target').value = '';
  el('market-target').placeholder = selected.hint;
  el('market-target').inputMode = nativeBlock ? 'numeric' : 'text';
  el('market-target-label').textContent = selected.target;
  el('draft-source').textContent = selected.rule ? `${selected.source}. ${selected.rule}` : 'Describe what will settle the market.';
  el('link-market').open = false;
  el('market-published-odds').hidden = !source;
  el('venue-schedule').hidden = true;
  el('link-market').hidden = Boolean(source);
  el('market-accept').value = '2250';
  el('venue-observation-option')?.remove();
  el('market-observe').value = '9000';
  el('market-report').value = '9000';
  el('market-alternate-odds').checked = false;
  el('market-pot').value = '0.002';
  el('market-yes-stake').value = '';
  el('market-no-stake').value = '';
  el('match-payout').value = '';
  updateDraftOdds();
  el('create').scrollIntoView({ block: 'start' });
  el(nativeBlock ? 'market-target' : 'market-question').focus({ preventScroll: true });
  notice('draft-notice');
}

function scheduleDetails(pin) {
  return Object.entries(venueScheduleFields).filter(([key]) => pin.schedule?.[key])
    .map(([key, label]) => [label, pin.schedule[key]]);
}

function useVenueObservation(pin) {
  const target = Date.parse(pin.schedule.expectedResolutionAt ?? pin.schedule.closesAt);
  const observe = el('market-observe');
  let option = el('venue-observation-option');
  if (!Number.isFinite(target) || target <= Date.now()) {
    option?.remove();
    if (!value('market-observe')) observe.value = '9000';
    return;
  }
  if (!option) {
    option = node('option', 'Approximate venue schedule');
    option.id = 'venue-observation-option';
    observe.append(option);
  }
  option.value = String(Math.max(1, Math.ceil((target - Date.now()) / 400) - Number(value('market-accept'))));
  observe.value = option.value;
}

function selectVenueMarket(row, post) {
  if (!row) return;
  const market = { version: 1, source: row.source, id: row.id, rulesSha256: row.rulesSha256, schedule: venueSchedule(row) };
  if (!validSourcePin(market)) return;
  const venue = sourceNames[market.source];
  selectTemplate({ question: row.title, source: venue + ' market ' + row.id,
    target: 'Exact venue market', hint: '',
    rule: 'Use the official final Yes or No result from the named market under the committed rules hash. An unpublished, disputed, or changed result cannot establish a verdict.' },
  post, market, publishedLine(row.source, row.quote, row.observedAt));
  el('market-target').value = row.sourceUrl;
  el('market-venue').value = market.source;
  el('market-venue-id').value = market.id;
  const rules = el('venue-rules');
  const url = URL.parse(row.marketPage || row.sourceUrl);
  const officialHost = market.source === 'kalshi' ? ['kalshi.com', 'api.elections.kalshi.com'] : ['polymarket.com', 'gamma-api.polymarket.com'];
  rules.hidden = !url || url.protocol !== 'https:' || !officialHost.includes(url.hostname) ||
    Boolean(url.username || url.password || url.port);
  if (!rules.hidden) rules.href = url.href;
  const schedule = scheduleDetails(market);
  details(el('venue-schedule'), schedule);
  el('venue-schedule').hidden = schedule.length === 0;
  useVenueObservation(market);
  if (el('venue-observation-option')) el('market-report').value = '216000';
}

async function fetchVenueMarket(source, id) {
  requireValue(sourceIdValid(source, id), 'Enter an exact market ID for the selected venue.');
  const query = new URLSearchParams({ source, id });
  const response = await fetch('/api/market-feeds?' + query, { signal: AbortSignal.timeout(9000) });
  const data = await response.json();
  requireValue(response.ok, data.error || 'Could not fetch the venue market.');
  const row = data.market;
  requireValue(data.format === 'foundra-aura/market-quote/v1' && row?.source === source && row.id === id &&
    validSourcePin({ version: 1, ...row }), 'The quote did not match the requested venue market.');
  return { ...row, observedAt: data.observedAt };
}

window.addEventListener('aura-market-source', event => selectVenueMarket(event.detail));
el('attach-market').addEventListener('click', event => void action(event.currentTarget, 'draft-notice', async () => {
  const revision = draftRevision;
  const row = await fetchVenueMarket(value('market-venue'), value('market-venue-id'));
  if (revision === draftRevision) selectVenueMarket(row, xPost);
}));
el('venue-draft-form').addEventListener('submit', event => {
  event.preventDefault();
  void action(event.submitter, 'venue-draft-notice', async () => {
    const revision = draftRevision;
    const row = await fetchVenueMarket(value('venue-draft-source'), value('venue-draft-id'));
    if (revision === draftRevision) selectVenueMarket(row);
  });
});
el('draft-from-solana').addEventListener('click', () => selectTemplate(templates[0]));
function selectLiveChallenge(challenge) {
  selectTemplate(templates[0]);
  liveChallenge = challenge;
  el('market-question').value = blockMarketQuestion(challenge.minimumTransactions);
  el('market-target').value = String(challenge.minimumTransactions);
  el('market-target').readOnly = true;
  el('link-market').hidden = true;
  el('relative-deadlines').hidden = true;
  el('challenge-deadlines').hidden = false;
  el('challenge-deadlines').textContent = `Fund before slot ${challenge.acceptBy}. Observe slots ${challenge.cutoff}–${challenge.cutoff + 63}. Report before slot ${challenge.reportBy}.`;
  el('market-yes-stake').value = '0.0002';
  el('market-no-stake').value = '0.0002';
  updateDraftOdds();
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
  const label = node('label', `Publisher ${index + 1} wallet`);
  const input = document.createElement('input');
  input.id = `market-publisher-${index}`;
  input.maxLength = 44;
  input.autocomplete = 'off';
  input.spellcheck = false;
  label.htmlFor = input.id;
  field.append(label, input);
  el('market-publishers').append(field);
}

el('x-form').addEventListener('submit', event => {
  event.preventDefault();
  void action(event.submitter, 'x-notice', async () => {
    const revision = draftRevision;
    const sourceLink = value('x-link');
    const pastedText = value('x-text');
    const id = sourceLink ? parseXPostId(sourceLink) : undefined;
    let post = pastedText;
    const fetched = !post && Boolean(id);
    if (fetched) {
      const response = await fetch(`/api/x-post?id=${id}`, { signal: AbortSignal.timeout(10_000) });
      requireValue(response.ok, 'X lookup is unavailable here. Paste the post text to continue.');
      const loaded = await response.json();
      requireValue(loaded.id === id, 'The returned X post did not match this link.');
      post = loaded.text;
    }
    if (revision !== draftRevision || value('x-link') !== sourceLink || value('x-text') !== pastedText) return;
    const draft = draftFromPost(post);
    selectTemplate(templates.at(-1), { ...draft, origin: fetched ? 'x-api' : 'user-pasted',
      ...(id ? { url: `https://x.com/i/web/status/${id}` } : {}) });
    notice('draft-notice', 'Review the question and add the source and result rule.');
  });
});

function readableTerms(document) {
  if (!document) return [];
  try {
    const { question, source, target, rule, marketSource } = JSON.parse(document);
    const block = readBlockTerms(document);
    const blockCondition = block && blockMarketQuestion(block.minimumTransactions);
    return [['Question', question], ['Native block condition', blockCondition === question ? undefined : blockCondition],
      ['Evidence source', source], ['Observation', target],
      ...(validSourcePin(marketSource) ? [['Venue rules SHA-256', marketSource.rulesSha256], ...scheduleDetails(marketSource)] : []),
      ['Result rule', rule === target ? undefined : rule]].filter(([, text]) => typeof text === 'string' && text.trim());
  } catch {
    return [];
  }
}

function reviewFields(market, quote) {
  const pairs = [...readableTerms(market.termsDocument), ...pricingFields(market.termsDocument, market.yesStake, market.noStake),
    ['Market', market.market], ['Terms SHA-256', hex(market.termsHash)], ['Yes wallet', market.yesWallet],
    ['No wallet', market.noWallet], ['Yes stake', solText(market.yesStake)], ['No stake', solText(market.noStake)],
    ...(market.payout ? [] : [['Potential winner payout', solText(market.yesStake + market.noStake)]]),
    ['Accept by slot', String(market.acceptBy)], ['Observation cutoff slot', String(market.cutoff)],
    ['Report by slot', String(market.reportBy)], ['Publishers', market.publishers.join(' · ')]];
  if (quote) pairs.push(['Yes wallet funding debit', solText(market.yesStake + BigInt(quote.rent) + BigInt(quote.fee))],
    ['No wallet funding debit', solText(market.noStake)],
    ['Rent deposit paid by Yes', solText(quote.rent)], ['Funding fee paid by Yes', solText(quote.fee)]);
  return pairs;
}

function pricingFields(document, yes, no) {
  const pricing = readWagerPricing(document, yes, no);
  const pairs = [['Wager moneyline', oddsText(yes, no)]];
  if (pricing?.line) pairs.push(['Published moneyline at review', publishedText(pricing.line) + ' · ' + publishedKind(pricing.line)],
    ['Quote retrieved at', pricing.line.observedAt],
    ['Odds agreement', pricing.mode === 'override' ? 'Proposed deviation. Both wallets must accept it.' : 'Published stake split.']);
  else if (pricing) pairs.push(['Odds agreement', 'Custom odds. Both wallets must accept them.']);
  return pairs;
}

function checkDraftVenue(row) {
  requireValue(sameVenueTerms(marketSource, row), 'Venue rules or schedule changed. Reload the market and review its terms.');
  requireValue(row.status === 'open', 'This venue market is no longer open for new wagers.');
  const closes = Date.parse(marketSource.schedule?.closesAt);
  requireValue(!Number.isFinite(closes) || closes > Date.now(),
    'The published closing time has passed. Reload the market to check for a new schedule.');
}

el('market-form').addEventListener('input', event => {
  discardDraftReview();
  if (event.target.id === 'market-target' && template?.id === 'block' && !marketSource) {
    el('market-question').value = previewBlockQuestion(value('market-target'));
  }
  if (event.target.id === 'market-pot' || event.target.id === 'market-alternate-odds') updateDraftOdds();
  if (['market-yes-stake', 'market-no-stake'].includes(event.target.id)) updateDraftPayoff();
});
el('match-stakes').addEventListener('click', event => void action(event.currentTarget, 'draft-notice', async () => {
  const result = matchStakeCaps(...['match-payout', 'market-yes-stake', 'market-no-stake']
    .map(id => BigInt(solToLamports(value(id)))));
  requireValue(result, 'These stake limits cannot fund the requested payout.');
  el('market-yes-stake').value = solText(result.yes).replace(/ SOL$/, '');
  el('market-no-stake').value = solText(result.no).replace(/ SOL$/, '');
  discardDraftReview();
  updateDraftPayoff();
  notice('draft-notice', 'Quoted ' + solText(result.yes) + ' for Yes and ' + solText(result.no) + ' for No. Review both stakes before signing.');
}));
el('market-form').addEventListener('submit', event => {
  event.preventDefault();
  void action(event.submitter, 'draft-notice', async () => {
    discardDraftReview();
    const revision = draftRevision;
    if (marketSource) {
      const row = await fetchVenueMarket(marketSource.source, marketSource.id);
      if (revision !== draftRevision) return;
      checkDraftVenue(row);
      if (el('market-observe').selectedOptions[0]?.id === 'venue-observation-option') useVenueObservation(marketSource);
      line = publishedLine(row.source, row.quote, row.observedAt);
      updateDraftOdds();
      requireValue(line, 'A current published moneyline is unavailable for this market.');
    }
    requireValue(value('market-yes-stake') && value('market-no-stake'), marketSource && !el('market-alternate-odds').checked
      ? 'Enter a total wager that gives each side at least one lamport.' : 'Enter both stakes to propose odds.');
    const yesStake = stake('market-yes-stake');
    const noStake = stake('market-no-stake');
    const pricing = wagerPricing(marketSource, line, yesStake, noStake);
    const termsDocument = marketTerms(template, value('market-question'), value('market-target'), xPost, marketSource, pricing);
    el('market-document').textContent = termsDocument;
    details(el('market-commitments'), [...readableTerms(termsDocument), ...pricingFields(termsDocument, yesStake, noStake),
      ...(liveChallenge ? [['Accept by slot', String(liveChallenge.acceptBy)], ['Observation cutoff slot', String(liveChallenge.cutoff)],
        ['Report by slot', String(liveChallenge.reportBy)]] : []),
      ['Yes stake', solText(yesStake)], ['No stake', solText(noStake)]]);
    el('market-review').hidden = false;
    el('sign-offer').hidden = true;
    el('offer-odds-confirmation').hidden = true;
    if (!PROOF_MARKET_PROGRAM) {
      notice('draft-notice', 'Draft only. The v3 devnet rollout is pending.');
      return;
    }
    const yesWallet = connected();
    if (!yesWallet) return;
    const invite = await chain.makeInvite({ termsDocument, yesWallet, noWallet: value('market-opponent'),
      publishers: Array.from({ length: 3 }, (_, index) => value(`market-publisher-${index}`)),
      yesStake, noStake,
      challengeId: liveChallenge?.id,
      acceptSlots: value('market-accept'), observeSlots: value('market-observe'), reportSlots: value('market-report') });
    const market = await chain.review(invite);
    const quote = await chain.quote(market);
    // Discard a quote obtained while the user was editing the offer.
    if (revision !== draftRevision) return;
    outgoing = { invite, market, quote };
    details(el('market-commitments'), reviewFields(market, quote));
    el('sign-offer').textContent = 'Sign offer';
    el('sign-offer').hidden = false;
    el('offer-odds-confirmation').hidden = false;
  });
});

el('sign-offer').addEventListener('click', event => void action(event.currentTarget, 'draft-notice', async () => {
  const review = outgoing;
  requireValue(review, 'Review the exact terms again.');
  requireValue(el('offer-odds-agreed').checked, 'Agree to the exact wager odds before signing.');
  if (wallet.account?.address !== review.market.yesWallet) {
    notice('draft-notice', 'Connect the Yes wallet from the reviewed market.');
    wallet.prompt();
    return;
  }
  if (marketSource) {
    const row = await fetchVenueMarket(marketSource.source, marketSource.id);
    if (outgoing !== review) return;
    try { checkDraftVenue(row); }
    catch (error) {
      discardDraftReview();
      throw error;
    }
    const latest = publishedLine(row.source, row.quote, row.observedAt);
    if (!latest || latest.yesBps !== line.yesBps) {
      line = latest;
      discardDraftReview();
      updateDraftOdds();
      throw new Error(latest ? 'The published moneyline moved. Review and agree to the current odds.' : 'The published moneyline is unavailable.');
    }
  }
  const approval = await chain.approve(review.market, review.quote, (transaction, payer) => {
    requireValue(outgoing === review && el('offer-odds-agreed').checked, 'Review and agree to the current odds before signing.');
    return wallet.sign(transaction, payer);
  }, el('offer-odds-agreed').checked);
  if (outgoing !== review) return;
  el('outgoing-invite').value = shareMarketInvite(location.href, review.invite, approval);
  el('sign-offer').textContent = 'Sign a fresh invite';
  el('share-invite').hidden = typeof navigator.share !== 'function';
  el('share-offer').hidden = false;
  el('offer-refresh-line').hidden = !marketSource;
  if (marketSource) void displayVenueLine('offer', marketSource, review.market, () => outgoing === review);
  notice('draft-notice', 'Invite signed. Share it while the transaction is still fresh.');
}));

function resetInvite() {
  incoming = undefined;
  fundedInvite = undefined;
  inviteReference = undefined;
  el('invite-refresh-line').hidden = true;
  el('funding-links').hidden = true;
  el('invite-odds-agreed').checked = false;
  notice('invite-live-moneyline');
  el('invite-review').hidden = true;
  notice('invite-notice');
  return ++inviteRevision;
}

function updateAcceptButton() {
  const account = wallet.account?.address;
  el('accept-market').textContent = !account ? 'Connect No wallet' :
    account === incoming?.market.noWallet ? 'Sign and fund with test SOL' : 'Switch to No wallet';
}

async function showInvite(link) {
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
    details(el('invite-commitments'), reviewFields(market, ready ? approval.quote : undefined));
    el('invite-odds-confirmation').hidden = !ready;
    el('accept-market').hidden = !ready;
    el('invite-document').textContent = market.termsDocument;
    updateAcceptButton();
    el('invite-review').hidden = false;
    notice('invite-notice', message ?? 'Invite verified. Review the stakes and evidence rules before signing.');
    const pin = sourcePin(new TextEncoder().encode(market.termsDocument));
    if (pin) {
      inviteReference = { pin, market };
      el('invite-refresh-line').hidden = false;
      void displayVenueLine('invite', pin, market, () => revision === inviteRevision);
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

async function displayVenueLine(target, pin, market, current) {
  const locked = 'Signed wager · ' + oddsText(market.yesStake, market.noStake);
  const output = target + '-live-moneyline';
  const refresh = el(target + '-refresh-line');
  const request = {};
  referenceRequests.set(target, request);
  refresh.disabled = true;
  notice(output, locked + '. Checking the venue line…');
  let message = 'The latest venue moneyline is unavailable.';
  try {
    const row = await fetchVenueMarket(pin.source, pin.id);
    const latest = publishedLine(row.source, row.quote, row.observedAt);
    if (latest && sameVenueTerms(pin, row)) {
      const matches = splitMoneyline(market.yesStake + market.noStake, latest.yesBps)?.yes === market.yesStake;
      message = 'Latest venue moneyline · ' + publishedText(latest) + (matches ? '. The signed wager matches this stake split.' : '. The signed odds differ from this quote.');
    } else if (!sameVenueTerms(pin, row)) {
      message = 'The venue has updated the market’s terms.';
    }
  } catch { /* The invite remains reviewable using its signed stakes. */ }
  if (referenceRequests.get(target) !== request) return;
  refresh.disabled = false;
  if (current()) notice(output, locked + '. ' + message);
}

el('offer-refresh-line').addEventListener('click', () => {
  const review = outgoing;
  const pin = marketSource;
  if (review && pin) void displayVenueLine('offer', pin, review.market, () => outgoing === review);
});
el('invite-refresh-line').addEventListener('click', () => {
  const reference = inviteReference;
  if (reference) void displayVenueLine('invite', reference.pin, reference.market, () => inviteReference === reference);
});
setInterval(() => {
  if (document.hidden) return;
  for (const target of ['offer', 'invite']) {
    const refresh = el(target + '-refresh-line');
    if (refresh.getClientRects().length) refresh.click();
  }
}, 30_000);

el('incoming-invite').addEventListener('input', resetInvite);
el('invite-form').addEventListener('submit', event => {
  event.preventDefault();
  void action(event.submitter, 'invite-notice', () => showInvite(value('incoming-invite')));
});
el('accept-market').addEventListener('click', event => void action(event.currentTarget, 'invite-notice', async () => {
  const reviewed = incoming;
  requireValue(reviewed && value('incoming-invite') === reviewed.link, 'Review the current invite first.');
  if (wallet.account?.address === reviewed.market.noWallet) {
    requireValue(el('invite-odds-agreed').checked, 'Agree to the exact wager odds before signing.');
  }
  if (wallet.account?.address !== reviewed.market.noWallet) {
    notice('invite-notice', `Connect the designated No wallet (${reviewed.market.noWallet}).`);
    wallet.prompt();
    return;
  }
  const id = await chain.fund(reviewed.market, reviewed.approval, (transaction, payer) => {
    requireValue(incoming === reviewed, 'The invite changed. Review the current link before signing.');
    requireValue(el('invite-odds-agreed').checked, 'Agree to the current odds before signing.');
    return wallet.sign(transaction, payer);
  }, el('invite-odds-agreed').checked);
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

async function fileBytes(id) {
  const file = el(id).files[0];
  if (!file) return undefined;
  requireValue(file.size <= 32 * 1024, 'Upload a document of at most 32 KiB.');
  return new Uint8Array(await file.arrayBuffer());
}

function sourcePin(terms) {
  try {
    const { marketSource } = JSON.parse(new TextDecoder('utf-8', { fatal: true }).decode(terms));
    return validSourcePin(marketSource) ? marketSource : undefined;
  } catch { return undefined; }
}

async function checkProofFiles() {
  const revision = ++checkRevision;
  const snapshot = settlement;
  proofFiles = undefined;
  el('download-proof').disabled = true;
  if (!snapshot) return;
  const [uploadedTerms, uploadedEvidence] = await Promise.all([fileBytes('terms-file'), fileBytes('evidence-file')]);
  const terms = uploadedTerms ?? suppliedDocuments?.terms;
  const evidence = uploadedEvidence ?? suppliedDocuments?.evidence;
  const checks = await documentChecks(snapshot.record, terms, evidence);
  if (revision !== checkRevision || snapshot !== settlement) return;
  const block = checks.terms === 'matched' && readBlockTerms(terms);
  el('fetch-market-evidence').hidden = checks.terms !== 'matched' || !(block || sourcePin(terms));
  el('fetch-market-evidence').textContent = block ? 'Read finalized block evidence' : 'Fetch the committed result';
  el('save-market-evidence').hidden = checks.terms !== 'matched' || sourceEvidence?.market !== snapshot.market;
  el('proof-status').textContent = checks.complete ?
    'The settlement amounts and document hashes match the finalized market account.' :
    `Terms: ${checks.terms}. Evidence: ${checks.evidence}.`;
  if (checks.complete) {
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
  requireValue(file && file.size <= 128 * 1024, 'Choose an Aura proof bundle of at most 128 KiB.');
  const proof = JSON.parse(await file.text());
  requireValue(proof?.format === 'foundra-aura/audit/v1' && proof.program === PROOF_MARKET_PROGRAM,
    'This proof uses a different Aura program or format.');
  const decode = raw => Uint8Array.from(atob(raw), char => char.charCodeAt(0));
  await inspectBundle(proof.market, { terms: decode(proof.terms), evidence: proof.evidence ? decode(proof.evidence) : undefined });
}));
async function fetchVenueEvidence(pin) {
  const query = new URLSearchParams({ source: pin.source, id: pin.id, rulesSha256: pin.rulesSha256 });
  const response = await fetch('/api/market-evidence?' + query, { signal: AbortSignal.timeout(17_000) });
  const result = await response.json();
  requireValue(response.ok, result.error ?? 'The committed result is unavailable.');
  const document = JSON.parse(result.document);
  requireValue(document.format === 'foundra-aura/prediction-market-result/v1' && document.source === pin.source &&
    document.id === pin.id && document.rulesSha256 === pin.rulesSha256 && ['yes', 'no'].includes(result.verdict) &&
    document.verdict === result.verdict && hex(await hashAuraDocument(result.document)) === result.evidenceSha256,
  'The returned evidence does not match the committed market.');
  return result;
}

el('fetch-market-evidence').addEventListener('click', event => void action(event.currentTarget, 'audit-notice', async () => {
  const snapshot = settlement;
  const revision = checkRevision;
  const terms = await fileBytes('terms-file') ?? suppliedDocuments?.terms;
  const pin = sourcePin(terms);
  const block = readBlockTerms(terms);
  requireValue(snapshot && (pin || block) && (await documentChecks(snapshot.record, terms)).terms === 'matched',
    'Provide the exact committed terms for this market.');
  const result = block ? await chain.observeFinalizedBlock(snapshot.record, terms) : await fetchVenueEvidence(pin);
  if (settlement?.market !== snapshot.market || revision !== checkRevision) return;
  sourceEvidence = { market: snapshot.market, ...result };
  el('evidence-file').value = '';
  el('report-outcome').value = result.verdict;
  suppliedDocuments = { terms, evidence: new TextEncoder().encode(result.document) };
  await checkProofFiles();
  const outcome = result.verdict.toUpperCase();
  notice('audit-notice', block ? `Finalized block ${result.slot} contained ${result.count} transactions. Verdict ${outcome}.` :
    `Retrieved the official ${outcome} result. Review the evidence before signing a report.`);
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
  const uploaded = await fileBytes('evidence-file');
  const usesSource = !uploaded && sourceEvidence?.market === market;
  const evidence = uploaded ?? (usesSource ? suppliedDocuments?.evidence : undefined);
  requireValue(evidence, 'Choose the exact evidence file.');
  requireValue(!usesSource || value('report-outcome') === sourceEvidence.verdict, 'Use the verdict recorded in the fetched source evidence.');
  const signature = await chain.report(market, payer, value('report-outcome'), evidence, wallet.sign);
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
  if (!new URLSearchParams(location.hash.slice(1)).has('invite')) return;
  const link = location.href;
  el('incoming-invite').value = link;
  el('invite').scrollIntoView({ block: 'start' });
  void showInvite(link).catch(error => notice('invite-notice', error.message, true));
}
window.addEventListener('hashchange', openLinkedInvite);
openLinkedInvite();

const pageParams = new URL(location.href).searchParams;
const linkedMarket = pageParams.get('market');
if (linkedMarket && /^[1-9A-HJ-NP-Za-km-z]{32,44}$/.test(linkedMarket)) {
  selectAuditMarket(linkedMarket);
  el('audit-form').requestSubmit(el('audit-form').querySelector('button[type="submit"]'));
}

const linkedPost = pageParams.get('post');
if (linkedPost) {
  try {
    parseXPostId(linkedPost);
    el('x-link').value = linkedPost;
  } catch {
    notice('x-notice', 'Use a direct link to a public X post.', true);
  }
}
