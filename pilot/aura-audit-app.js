import { AUDIT_PROGRAM, createAuraAudit } from './aura-audit-chain.js';
import { hex, solText } from './direct-wire.js';

const $ = id => document.getElementById(id);
const client = createAuraAudit();
const integer = new Intl.NumberFormat('en-US').format;
const statuses = { funded: 'Funded', 'paid-yes': 'Yes paid', 'paid-no': 'No paid',
  'refunded-inconclusive': 'Inconclusive refund', 'refunded-expired': 'Expiry refund' };
const receiptLabels = { missing: 'Account missing', mismatch: 'Receipt does not match the commitment',
  present: 'Publisher matches', verified: 'Publisher and report digest match' };
let challenge;
let selection = 0;

function element(tag, text, className) {
  const node = document.createElement(tag);
  if (text) node.textContent = text;
  if (className) node.className = className;
  return node;
}

function notice(id, message = '', error = false) {
  const field = $(id);
  field.textContent = message;
  field.hidden = !message;
  field.classList.toggle('error', error);
}

function explorer(label, key, className = 'button quiet external') {
  const node = element('a', label, className);
  node.href = 'https://explorer.solana.com/address/' + encodeURIComponent(key) + '?cluster=devnet';
  node.target = '_blank';
  node.rel = 'noopener noreferrer';
  return node;
}

function definition(label, value) {
  const row = element('div');
  const field = element('dd');
  field.append(value);
  row.append(element('dt', label), field);
  return row;
}

function render(record, receiptStatuses) {
  const { status, terms, payout, bounds } = record;
  const paymentLabel = !payout ? ' stake' : status.startsWith('refunded-') ? ' refunded' : ' received';
  $('audit-result').hidden = false;
  $('outcome-title').textContent = payout ? 'Replayed result' : 'Funded challenge';
  $('audit-status').textContent = statuses[status];
  $('audit-status').className = 'status' + (status === 'paid-yes' ? ' yes' : status === 'paid-no' ? ' no' : '');
  $('audit-question').textContent = 'Did the first finalized block in the observation window contain more than ' +
    integer(terms.rule.strike) + ' transactions?';
  $('audit-payment').replaceChildren(...['yes', 'no'].map(side => {
    const card = element('div');
    const label = side === 'yes' ? 'Yes' : 'No';
    card.append(
      element('small', label + paymentLabel),
      element('strong', solText(payout ? payout[side + 'Amount'] : terms[side + 'Stake'])),
      explorer(record[side + 'Wallet'], record[side + 'Wallet'], 'text-button audit-address-link'),
    );
    return card;
  }));
  $('audit-terms').replaceChildren(
    definition('Account address', record.record),
    definition('Observation cutoff slot', integer(terms.cutoff)),
    definition('Resolve by slot', integer(terms.resolveBy)),
    ...(payout ? [definition('Closed at slot', integer(record.finalSlot))] : []),
    definition('Funded stakes', solText(terms.yesStake) + ' Yes · ' + solText(terms.noStake) + ' No'),
    definition('Observation ID', hex(terms.rule.observationId)),
  );
  $('audit-links').replaceChildren($('copy-audit'), explorer('Solana account', record.record), explorer('Aura v2 program', AUDIT_PROGRAM));
  $('audit-receipts').replaceChildren(...terms.rule.sources.map((source, i) => {
    const row = element('article');
    const comparison = receiptStatuses?.[i];
    const interval = bounds?.[i];
    const report = interval && (interval[0] === interval[1] ? 'Reported count · ' + integer(interval[0]) :
      'Reported interval · ' + interval.map(integer).join(' to '));
    row.append(element('h3', 'Publisher ' + (i + 1)),
      explorer(source.publisher, source.publisher, 'text-button audit-address-link'),
      explorer('Receipt account', source.receipt, 'text-button external'),
      ...(report ? [element('p', report, 'muted')] : []),
      ...(comparison ? [element('p', receiptLabels[comparison], comparison === 'mismatch' ? 'audit-mismatch' : 'muted')] : []),
    );
    return row;
  }));
}

function readAddress(input) {
  const value = input.trim();
  if (/^[1-9A-HJ-NP-Za-km-z]{32,44}$/.test(value)) return value;
  if (/^https?:\/\//.test(value)) return new URLSearchParams(new URL(value).hash.slice(1)).get('record') ?? '';
  return '';
}

async function audit(input) {
  const ticket = ++selection;
  challenge = undefined;
  $('audit-result').hidden = true;
  $('audit-share-field').hidden = true;
  $('audit-submit').disabled = true;
  $('check-receipts').disabled = false;
  notice('receipt-notice');
  notice('audit-notice', 'Reading finalized Solana account…');
  try {
    const record = readAddress(input);
    if (!record) throw new Error('Enter an Aura v2 account address or a shareable audit link.');
    const result = await client.audit(record);
    if (ticket !== selection) return;
    challenge = result;
    $('audit-address').value = challenge.record;
    const url = new URL(location.href);
    url.hash = new URLSearchParams({ record: challenge.record }).toString();
    history.replaceState(null, '', url);
    render(result);
    notice('audit-notice', result.payout ? 'The replay matches the stored result.' : 'Account terms verified.');
  } catch (error) {
    if (ticket === selection) notice('audit-notice', error.message, true);
  } finally {
    if (ticket === selection) $('audit-submit').disabled = false;
  }
}

$('audit-form').addEventListener('submit', event => {
  event.preventDefault();
  audit($('audit-address').value);
});
function openHash() {
  const record = new URLSearchParams(location.hash.slice(1)).get('record');
  if (record) audit(record);
}
window.addEventListener('hashchange', openHash);
openHash();

$('copy-audit').addEventListener('click', async () => {
  try {
    await navigator.clipboard.writeText(location.href);
    notice('audit-notice', 'Audit link copied.');
  } catch {
    $('audit-share').value = location.href;
    $('audit-share-field').hidden = false;
    $('audit-share').focus();
    $('audit-share').select();
  }
});

$('check-receipts').addEventListener('click', async () => {
  const ticket = selection;
  const record = challenge;
  $('check-receipts').disabled = true;
  notice('receipt-notice', 'Reading the three committed receipt accounts…');
  try {
    const results = await client.receipts(record);
    if (ticket !== selection) return;
    render(record, results);
    const verified = results.every(state => state === 'verified');
    const mismatch = results.some(state => state === 'mismatch');
    notice('receipt-notice', verified ? 'All three receipts match the recorded reports.' :
      mismatch ? 'At least one receipt differs from the record.' : 'Receipt account status shown above.', mismatch);
  } catch (error) {
    if (ticket === selection) notice('receipt-notice', error.message, true);
  } finally {
    if (ticket === selection) $('check-receipts').disabled = false;
  }
});
