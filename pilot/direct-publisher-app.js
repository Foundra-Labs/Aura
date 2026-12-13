import { createDirectChain } from './direct-chain.js';
import { BLOCK_FEED, newRecord, readPublisherPair, readShare, recordUrl, solText, solToLamports } from './direct-wire.js';
import { createWalletAccess, useRecord } from './direct-wallet.js';

const $ = id => document.getElementById(id);
const chain = createDirectChain();
const format = new Intl.NumberFormat('en-US');
const phases = {
  waiting: 'Wait for the observation window to finalize.',
  ready: 'The observation is ready to review.',
  unavailable: 'The committed receipt account is already in use.',
  closed: 'Reporting is closed.',
  anchored: 'The receipt is finalized on Solana.',
};
let challenge;
let view;
let quote;
let verification;
let pending;
let publicationInFlight = false;
let reportBusy = false;
const wallet = createWalletAccess(() => {
  quote = undefined;
  view = undefined;
  verification = undefined;
  pending = undefined;
  publicationInFlight = false;
  showPair();
  render();
  if (challenge && !reportBusy) withReport(refresh);
});

function message(id, text = '', error = false) {
  const field = $(id);
  field.hidden = !text;
  field.textContent = text;
  field.classList.toggle('error', error);
}

async function withReport(callback) {
  if (reportBusy) return;
  reportBusy = true;
  message('report-notice');
  render();
  try {
    await callback();
  } catch (error) {
    message('report-notice', error.message, true);
  } finally {
    reportBusy = false;
    render();
  }
}

function definitionList(id, entries) {
  $(id).replaceChildren(...entries.map(([label, value]) => {
    const row = document.createElement('div');
    const name = document.createElement('dt');
    const data = document.createElement('dd');
    name.textContent = label;
    data.textContent = value;
    row.append(name, data);
    return row;
  }));
}

function link(label, url) {
  const element = document.createElement('a');
  element.className = 'button quiet';
  element.href = url;
  element.textContent = label;
  return element;
}

function explorer(label, category, value) {
  const element = link(label, 'https://explorer.solana.com/' + category + '/' + value + '?cluster=devnet');
  element.classList.add('external');
  element.target = '_blank';
  element.rel = 'noopener noreferrer';
  return element;
}

const pairKey = publisher => 'aura-publisher-' + publisher;
const pendingKey = receipt => 'aura-publisher-tx-' + receipt;
const readySlot = item => format.format(BigInt(item.terms.cutoff) + 63n);
const limit = () => BigInt(solToLamports($('receipt-cap').value.trim()));

function showPair() {
  const pair = wallet.account ? localStorage.getItem(pairKey(wallet.account.address)) : null;
  $('pair-value').value = pair ?? '';
  $('saved-pair').hidden = pair === null;
  $('prepare-pair').textContent = pair ? 'Create another receipt address' : 'Create receipt address';
  message('pair-notice');
}

function render() {
  $('open-record').disabled = reportBusy;
  $('challenge-details').hidden = !challenge;
  if (!challenge) return;
  const { terms } = challenge;
  const seat = terms.sources.find(source => source.publisher === wallet.account?.address);
  definitionList('report-terms', [
    ['Challenge hash', challenge.challengeHash],
    ['Observation', 'Transaction count in the first finalized block in the 64-slot window'],
    ['First slot in window', format.format(BigInt(terms.cutoff))],
    ['Earliest review slot', readySlot(challenge)],
    ['Report before slot', format.format(BigInt(terms.resolveBy))],
    ...(seat ? [['Committed receipt', seat.receipt]] : []),
  ]);
  const state = !wallet.account ? 'Connect the devnet wallet named as a publisher.' :
    !seat ? 'This wallet is not a publisher for this challenge.' :
    publicationInFlight ? 'Submission is pending. Check devnet after it finalizes.' :
    verification ? (verification.matches ? 'Finalized receipt matches the observed block count.' :
      'The finalized receipt digest differs from the observed block count.') :
    view ? phases[view.phase] : 'Check devnet for the receipt status.';
  $('publisher-state').textContent = state;
  $('report-links').replaceChildren(
    link('View challenge', recordUrl(location.href, terms.record, challenge.opening)),
    ...(view?.phase === 'anchored' ? [explorer('Finalized receipt', 'address', view.receipt)] : []),
    ...(pending ? [explorer('Publisher transaction', 'tx', pending.signature)] : []),
  );
  const canReview = view?.phase === 'ready' && !publicationInFlight;
  $('receipt-cap').parentElement.hidden = !canReview;
  $('receipt-cap').disabled = reportBusy;
  $('refresh-report').disabled = reportBusy;
  $('quote-report').hidden = !canReview;
  $('quote-report').disabled = reportBusy;
  $('sign-report').hidden = !canReview || !quote;
  $('sign-report').disabled = reportBusy;
  const observation = quote?.observation ?? verification?.observation;
  const digest = quote?.digest ?? view?.digest;
  $('observation-result').hidden = !observation && !digest;
  definitionList('observation-result', [
    ...(observation ? [
      ['Finalized block slot', format.format(observation.blockSlot)],
      ['Block hash', observation.blockhash],
      ['Transaction count', format.format(observation.count)],
    ] : []),
    ...(digest ? [['Receipt digest', digest]] : []),
    ...(quote ? [
      ['Account rent deposit', solText(quote.topUp)],
      ['Estimated network fee', solText(quote.fee)],
      ['Total from publisher wallet', solText(quote.topUp + quote.fee)],
    ] : []),
  ]);
}

async function refresh() {
  const publisher = wallet.account?.address;
  const seat = challenge.terms.sources.find(source => source.publisher === publisher);
  quote = undefined;
  view = undefined;
  verification = undefined;
  pending = undefined;
  publicationInFlight = false;
  if (!seat) return;
  const status = await chain.publisherStatus(challenge, publisher);
  const saved = sessionStorage.getItem(pendingKey(seat.receipt));
  const submitted = saved ? JSON.parse(saved) : undefined;
  if (wallet.account?.address !== publisher) return;
  view = status;
  pending = submitted;
  if (status.phase === 'anchored') {
    const result = await chain.verifyPublication(challenge, status.digest);
    if (wallet.account?.address === publisher) verification = result;
  } else if (submitted && status.phase === 'ready') {
    const inFlight = await chain.pendingPublication(submitted.lifetime);
    if (wallet.account?.address === publisher) publicationInFlight = inFlight;
  }
}

async function load(input) {
  const { record, opening } = readShare(input);
  if (!record) throw new Error('Open the funded challenge link or enter its escrow address.');
  const recovered = await chain.recover(record, opening);
  if (recovered.terms.observation?.feed !== BLOCK_FEED || recovered.terms.observation.unit !== 'transactions') {
    throw new Error('The funded challenge does not use the Solana block-count rule.');
  }
  challenge = recovered;
  const url = recordUrl(location.href, record, recovered.opening, '/direct/publish/');
  history.replaceState(null, '', url);
  $('record-link').value = url;
  await refresh();
}

$('prepare-pair').addEventListener('click', async () => {
  const publisher = wallet.account?.address;
  if (!publisher) {
    wallet.prompt();
    return;
  }
  const control = $('prepare-pair');
  control.disabled = true;
  try {
    const record = await newRecord();
    await useRecord(record.address, { ...record, publisher, purpose: 'publisher-receipt' });
    localStorage.setItem(pairKey(publisher), JSON.stringify({ publisher, receipt: record.address }));
    if (wallet.account?.address === publisher) showPair();
  } catch (error) {
    message('pair-notice', error.message, true);
  } finally {
    control.disabled = false;
  }
});

$('copy-pair').addEventListener('click', async () => {
  const field = $('pair-value');
  try {
    const pair = readPublisherPair(field.value);
    await navigator.clipboard.writeText(JSON.stringify(pair));
    message('pair-notice', 'Publisher pair copied.');
  } catch {
    field.focus();
    field.select();
    message('pair-notice', 'Copy the selected publisher pair.');
  }
});

$('record-form').addEventListener('submit', event => {
  event.preventDefault();
  withReport(() => load($('record-link').value));
});
$('refresh-report').addEventListener('click', () => withReport(refresh));
$('receipt-cap').addEventListener('input', () => {
  quote = undefined;
  render();
});

$('quote-report').addEventListener('click', () => withReport(async () => {
  const publisher = wallet.account?.address;
  const record = await useRecord(view.receipt);
  if (record?.purpose !== 'publisher-receipt' || record.publisher !== publisher) {
    throw new Error('Open the browser profile that prepared this receipt address.');
  }
  const report = await chain.quotePublication(challenge, publisher, limit());
  if (wallet.account?.address === publisher) quote = report;
}));

$('sign-report').addEventListener('click', () => withReport(async () => {
  const reviewed = quote;
  quote = undefined;
  await chain.publish(challenge, reviewed, await useRecord(reviewed.receipt), limit(), wallet.sign, signature => {
    pending = { signature, lifetime: { blockhash: reviewed.lifetime.blockhash } };
    publicationInFlight = true;
    sessionStorage.setItem(pendingKey(reviewed.receipt), JSON.stringify(pending));
    render();
  });
  message('report-notice', 'Receipt submitted to Solana. Check devnet to verify finalization.');
}));

if (location.hash) withReport(() => load(location.href));
