import { ANCHOR, BLOCK_FEED, FORMAT, PROGRAM, makeApproval, makeInvite, newRecord, openApproval, readPublisherPair, readShare,
  recordUrl, reviewInvite, shareUrl, solText, solToLamports } from './direct-wire.js';
import { createDirectChain } from './direct-chain.js';
import { createWalletAccess, useRecord } from './direct-wallet.js';

const $ = id => document.getElementById(id);
const chain = createDirectChain();
const examples = fetch('/direct/examples.json').then(response => {
  if (!response.ok) throw new Error('The devnet examples could not be loaded.');
  return response.json();
});
const slots = new Intl.NumberFormat('en-US');
const formatSlot = value => slots.format(BigInt(value));
const statusText = { 'awaiting-approval': 'Awaiting both wallets', 'invite-expired': 'Invitation expired',
  funded: 'Stakes in escrow', 'paid-yes': 'Yes paid', 'paid-no': 'No paid',
  'refunded-inconclusive': 'Refunded · inconclusive', 'refunded-expired': 'Refunded · missing evidence or expiry' };
const resultNames = { yes: 'Yes payout', no: 'No payout', inconclusive: 'Inconclusive refund', expired: 'Expiry refund' };
let opened;
let approval;
let quote;
let result;
let example;
let pending;
let selection = 0;
const walletAccess = createWalletAccess(render);
const { sign, prompt: openWalletDialog } = walletAccess;

function showMessage(text = '', error = false, target = $('notice')) {
  target.textContent = text;
  target.hidden = !text;
  target.classList.toggle('error', error);
}

async function act(button, callback, target = $('notice')) {
  if (button) button.disabled = true;
  showMessage('', false, target);
  try {
    await callback();
  } catch (error) {
    showMessage(error.message, true, target);
  } finally {
    if (button) button.disabled = false;
  }
}

function element(tag, value, className) {
  const item = document.createElement(tag);
  if (value) item.textContent = value;
  if (className) item.className = className;
  return item;
}

function button(label, callback, kind = 'quiet', target = $('notice')) {
  const item = element('button', label, 'button ' + kind);
  item.type = 'button';
  item.addEventListener('click', () => act(item, callback, target));
  return item;
}

function explorer(label, key, resource = 'tx') {
  const item = element('a', label, 'button quiet external');
  item.href = 'https://explorer.solana.com/' + resource + '/' + encodeURIComponent(key) + '?cluster=devnet';
  item.target = '_blank';
  item.rel = 'noopener noreferrer';
  return item;
}

function views(mode, scroll = false) {
  for (const id of ['create', 'open', 'review']) $(id).hidden = id !== mode;
  for (const id of ['create', 'open']) {
    $(id + '-tab').classList.toggle('active', id === mode);
    $(id + '-tab').setAttribute('aria-pressed', String(id === mode));
  }
  if (mode !== 'review') selection += 1;
  if (scroll) $('workspace').scrollIntoView({ behavior: 'smooth', block: 'start' });
}

function fillDefinitions(parent, entries) {
  parent.replaceChildren(...entries.map(([label, value]) => {
    const row = element('div');
    row.append(element('dt', label), element('dd', value));
    return row;
  }));
}

function nameOfFeed(terms) {
  if (!terms.observation) return 'Committed numeric threshold · ' + terms.strike;
  if (terms.observation.feed === BLOCK_FEED) return 'Will the first finalized block in the 64-slot window contain more than ' +
    terms.strike + ' transactions?';
  return 'Did ' + terms.observation.feed + ' exceed ' + terms.strike + ' ' + terms.observation.unit + '?';
}

async function copy(text) {
  try {
    await navigator.clipboard.writeText(text);
    showMessage('Link copied.', false, $('funding-notice'));
  } catch {
    const input = element('textarea');
    input.value = text;
    input.readOnly = true;
    input.setAttribute('aria-label', 'Shareable Aura link');
    $('funding-notice').replaceChildren(input);
    $('funding-notice').hidden = false;
    input.focus();
    input.select();
  }
}

function keepLink() {
  history.replaceState(null, '', opened.opening ? recordUrl(location.href, opened.terms.record, opened.opening) :
    shareUrl(location.href, opened.link, approval));
}

async function checkStatus() {
  const selected = selection;
  const view = await chain.status(opened);
  if (selected !== selection) return;
  if (view.challengeHash !== opened.challengeHash) throw new Error('Devnet returned a different commitment.');
  result = view;
  render();
}

async function review({ link, approval: received, record, opening }, sample, scroll = true) {
  const current = ++selection;
  const invite = record ? await chain.recover(record, opening) : await reviewInvite(link);
  if (received) await openApproval(invite, received);
  if (current !== selection) return;
  opened = invite;
  example = sample;
  quote = undefined;
  approval = received;
  pending = sessionStorage.getItem('aura-pending-' + invite.challengeHash);
  result = sample ?? null;
  if (!sample) keepLink();
  showMessage('', false, $('funding-notice'));
  views('review', scroll);
  render();
  if (!sample) await checkStatus();
}

function fundingFee(q) {
  return solText(q.rentLamports) + ' account rent and ' + solText(q.feeLamports) + ' estimated network fee';
}

function render() {
  if (!opened) return;
  const terms = opened.terms;
  $('review-title').textContent = example ? resultNames[example.name] : 'Challenge terms';
  $('question').textContent = nameOfFeed(terms);
  $('challenge-state').textContent = pending && (!result || result.state === 'awaiting-approval')
    ? 'Funding submitted' : statusText[result?.state] ?? 'Checking devnet';
  $('challenge-state').className = 'status' + (result?.state === 'paid-yes' ? ' yes' : result?.state === 'paid-no' ? ' no' : '');
  const stakes = [['Yes', terms.yesStakeLamports, terms.yesWallet], ['No', terms.noStakeLamports, terms.noWallet]];
  $('review-stakes').replaceChildren(...stakes.map(([side, stake, wallet]) => {
    const card = element('div');
    card.append(element('strong', side + ' · ' + solText(stake)), element('small', wallet));
    return card;
  }));
  const payout = $('review-payout');
  const status = result?.state ?? '';
  const pot = solText(BigInt(terms.yesStakeLamports) + BigInt(terms.noStakeLamports));
  payout.textContent = status === 'paid-yes' ? pot + ' paid to the Yes wallet.' :
    status === 'paid-no' ? pot + ' paid to the No wallet.' : status.startsWith('refunded-') ?
      solText(terms.yesStakeLamports) + ' returned to Yes and ' + solText(terms.noStakeLamports) + ' returned to No.' : '';
  payout.hidden = !payout.textContent;
  fillDefinitions($('review-slots'), [
    ['Accept by slot', formatSlot(terms.acceptBy)], ['Observation cutoff', formatSlot(terms.cutoff)], ['Resolve by slot', formatSlot(terms.resolveBy)],
    ...(result ? [['Receipts on devnet', result.receiptCount + ' / 3']] : []),
    ...(result?.finalSlot && result.finalSlot !== '0' ? [['Finalized decision slot', formatSlot(result.finalSlot)]] : []),
    ...(quote ? [['Yes wallet opening costs', fundingFee(quote)]] : []),
  ]);
  fillDefinitions($('commitment'), [['Challenge hash', opened.challengeHash], ['Escrow account', terms.record],
    ['Observation ID', opened.observationId], ...terms.sources.flatMap((source, i) => [
      ['Publisher ' + (i + 1), source.publisher], ['Committed receipt ' + (i + 1), source.receipt],
    ])]);

  const notice = $('funding-notice');
  const actions = $('review-actions');
  const knownOpening = opened.opening ?? example?.funding ?? sessionStorage.getItem('aura-opening-' + opened.challengeHash);
  const funded = opened.opening || (result && !['awaiting-approval', 'invite-expired'].includes(result.state));
  actions.replaceChildren(funded
    ? button('Copy on-chain link', () => copy(recordUrl(location.href, terms.record, knownOpening)), 'quiet', notice)
    : button('Copy terms link', () => copy(shareUrl(location.href, opened.link)), 'quiet', notice));
  $('example-cases').hidden = !example;
  if (example) {
    $('proof-links').replaceChildren(explorer('Opening', example.funding), explorer('Result', example.settlement));
    const previous = selection;
    examples.then(items => {
      if (previous !== selection) return;
      $('example-cases').replaceChildren(...items.map(item => {
        const action = button(resultNames[item.name], () => review({ link: item.link }, item, false),
          'quiet', notice);
        action.setAttribute('aria-pressed', String(item.name === example.name));
        return action;
      }));
    }).catch(error => showMessage(error.message, true, notice));
    return;
  }
  $('proof-links').replaceChildren(...(pending ? [explorer('Funding transaction', pending)] : []),
    ...(result && !['awaiting-approval', 'invite-expired'].includes(result.state)
      ? [explorer('Escrow history', terms.record, 'address')] : []));
  if (knownOpening) $('proof-links').append(explorer('Opening', knownOpening));
  if (result?.state === 'funded') {
    if (terms.observation?.feed === BLOCK_FEED) {
      actions.append(button('Copy publisher link', () => copy(recordUrl(
        location.href, terms.record, knownOpening, '/direct/publish/')), 'quiet', notice));
    }
    const slot = BigInt(result.slot);
    const mode = slot >= BigInt(terms.resolveBy) ? 'refund' :
      terms.observation?.feed === BLOCK_FEED && slot >= BigInt(terms.cutoff) + 63n && result.receiptCount === 3 ? 'settle' : null;
    if (mode) actions.append(button(mode === 'refund' ? 'Refund expired challenge' : 'Verify and settle', async () => {
      if (!walletAccess.account) {
        openWalletDialog();
        return;
      }
      const { signature } = await chain.terminal(opened, walletAccess.account.address, mode, sign);
      $('proof-links').append(explorer('Submitted transaction', signature));
      showMessage('Transaction submitted to Solana. Check devnet after it finalizes.', false, notice);
    }, 'primary', notice));
    return;
  }
  if (result?.state !== 'awaiting-approval' || pending) return;
  if (!walletAccess.account) {
    actions.append(button('Connect wallet', openWalletDialog, 'primary', notice));
    return;
  }
  const wallet = walletAccess.account.address;
  if (wallet === terms.yesWallet) {
    const prepare = async () => {
      quote = await chain.quote(opened);
      render();
    };
    if (approval) {
      actions.append(button('Copy approval link', () => copy(shareUrl(location.href, opened.link, approval)), 'primary', notice));
      actions.append(button('Renew approval', async () => {
        approval = undefined;
        await prepare();
      }, 'quiet', notice));
    } else if (quote) {
      actions.append(button('Sign as Yes wallet', async () => {
        approval = await makeApproval(opened, quote, await useRecord(terms.record), sign);
        quote = undefined;
        keepLink();
        render();
        showMessage('Approval signed. Share it with the No wallet while the blockhash is fresh.', false, notice);
      }, 'primary', notice));
    } else {
      actions.append(button('Prepare funding', prepare, 'primary', notice));
    }
  } else if (wallet === terms.noWallet && approval) {
    actions.append(button('Accept and fund', async () => {
      const partial = await openApproval(opened, approval);
      const tx = await sign(partial, terms.noWallet);
      const { signature } = await chain.fund(opened, approval.quote, tx);
      pending = signature;
      sessionStorage.setItem('aura-pending-' + opened.challengeHash, signature);
      sessionStorage.setItem('aura-opening-' + opened.challengeHash, signature);
      render();
      showMessage('Funding submitted. Check devnet after it finalizes.', false, notice);
    }, 'primary', notice));
  } else {
    const hint = wallet === terms.noWallet ? 'Waiting for the Yes wallet’s signed funding link.' : 'Connect one of the two wallets in this invitation.';
    actions.append(element('span', hint, 'muted'));
  }
}

for (let i = 1; i <= 3; i++) {
  const row = element('div', '', 'form-grid source-row');
  for (const type of ['publisher', 'receipt']) {
    const field = element('div', '', 'field');
    const id = type + '-' + i;
    const input = element('input');
    input.id = input.name = id;
    input.required = true;
    input.maxLength = 44;
    input.spellcheck = false;
    input.autocomplete = 'off';
    input.placeholder = 'Solana address';
    const label = element('label', (type === 'publisher' ? 'Publisher ' : 'Receipt ') + i);
    label.htmlFor = id;
    field.append(label, input);
    row.append(field);
  }
  $('publisher-fields').append(row);
}

$('add-pair').addEventListener('click', () => act($('add-pair'), () => {
  const pair = readPublisherPair($('publisher-pair').value.trim());
  const slots = [1, 2, 3].map(i => ({ publisher: $('publisher-' + i), receipt: $('receipt-' + i) }));
  if (slots.some(slot => slot.publisher.value.trim() === pair.publisher || slot.receipt.value.trim() === pair.receipt)) {
    throw new Error('This publisher or receipt address is already listed.');
  }
  const empty = slots.find(slot => !slot.publisher.value.trim() && !slot.receipt.value.trim());
  if (!empty) throw new Error('Clear both addresses in a publisher seat first.');
  empty.publisher.value = pair.publisher;
  empty.receipt.value = pair.receipt;
  $('publisher-pair').value = '';
}));
for (const target of ['create', 'open']) {
  $(target + '-tab').addEventListener('click', () => views(target));
  $('hero-' + target).addEventListener('click', () => views(target, true));
}
$('open-example').addEventListener('click', event => act(event.currentTarget, async () => {
  const options = await examples;
  await review({ link: options[0].link }, options[0]);
}));
$('refresh').addEventListener('click', event => act(event.currentTarget, checkStatus, $('funding-notice')));
$('open-form').addEventListener('submit', event => {
  event.preventDefault();
  act($('open-button'), () => review(readShare($('invite-link').value)));
});
$('challenge-form').addEventListener('submit', event => {
  event.preventDefault();
  act($('review-button'), async () => {
    const creator = walletAccess.account?.address;
    if (!creator) {
      openWalletDialog();
      return;
    }
    const form = new FormData(event.currentTarget);
    const record = await newRecord();
    const { slot } = await chain.clock();
    const acceptBy = BigInt(slot) + BigInt(form.get('window'));
    const cutoff = acceptBy + 12n;
    const invite = { format: FORMAT, cluster: 'devnet', program: PROGRAM, anchorProgram: ANCHOR, record: record.address,
      yesWallet: creator, noWallet: form.get('opponent').trim(),
      yesStakeLamports: solToLamports(form.get('yesStake')), noStakeLamports: solToLamports(form.get('noStake')),
      acceptBy: String(acceptBy), cutoff: String(cutoff), resolveBy: String(cutoff + 4500n),
      strike: String(BigInt(form.get('strike'))), observation: { feed: BLOCK_FEED, unit: 'transactions' },
      sources: [1, 2, 3].map(i => ({ publisher: form.get('publisher-' + i).trim(), receipt: form.get('receipt-' + i).trim() })) };
    const link = makeInvite(invite);
    await reviewInvite(link);
    await useRecord(record.address, record);
    await review({ link });
  });
});
function openLocation() {
  if (location.hash) act(null, () => review(readShare(location.href), undefined, false));
}
window.addEventListener('hashchange', openLocation);
openLocation();
