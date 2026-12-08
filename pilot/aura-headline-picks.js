const headlines = [
  {
    id: 'goty-gta-vi-2026', category: 'Gaming', question: 'Will GTA VI win Game of the Year?',
    closesAt: '2026-12-11T00:15:00Z', source: 'The Game Awards',
    sourceUrl: 'https://thegameawards.com/categories/game-of-the-year',
    rule: 'Yes if The Game Awards names Grand Theft Auto VI the winner in its 2026 Game of the Year category. No if it names another game. The Players’ Voice award is separate.',
  },
  {
    id: 'heisman-smith-2026', category: 'Sports', question: 'Will Jeremiah Smith win the Heisman?',
    closesAt: '2026-12-12T23:45:00Z', source: 'Heisman Trophy Trust',
    sourceUrl: 'https://www.heisman.com/heisman-winners/',
    rule: 'Yes if the Heisman Trophy Trust names Ohio State wide receiver Jeremiah Smith as its 2026 winner. No if the trust names another winner.',
  },
  {
    id: 'fed-cut-december-2026', category: 'Markets', question: 'Will the Fed cut rates at its December meeting?',
    closesAt: '2026-12-09T18:45:00Z', source: 'Federal Reserve',
    sourceUrl: 'https://www.federalreserve.gov/monetarypolicy/fomccalendars.htm',
    rule: 'Yes if the upper end of the target range in the official December 8–9 FOMC statement is below 4.00%. No if it is 4.00% or higher. Use the statement for this meeting only.',
  },
  {
    id: 'us-cpi-november-2026', category: 'Markets', question: 'Will U.S. inflation come in at 3% or higher?',
    closesAt: '2026-12-10T13:25:00Z', source: 'Bureau of Labor Statistics',
    sourceUrl: 'https://www.bls.gov/schedule/news_release/cpi.htm',
    rule: 'Use the first November 2026 CPI release. Yes if Table 1 shows an unadjusted 12-month change of at least 3.0% for CPI-U, U.S. city average, all items. No below 3.0%.',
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
const incomingSide = url.searchParams.get('side');
const sharedSide = incomingSide === 'yes' || incomingSide === 'no' ? incomingSide : null;
const dateFormat = new Intl.DateTimeFormat(undefined,
  { month: 'short', day: 'numeric', hour: 'numeric', minute: '2-digit', timeZoneName: 'short' });

function pickLink(headline, side) {
  const link = new URL('/markets/', url.origin);
  link.searchParams.set('pick', headline.id);
  if (side) link.searchParams.set('side', side);
  if (headline.topic) link.searchParams.set('topic', headline.topic);
  link.hash = 'picks';
  return link;
}

function pickCard(headline) {
  const { id, category, question, closesAt, source, sourceUrl, rule } = headline;
  let pick = getSavedPick(id);
  const closeTime = Date.parse(closesAt);
  const isOpen = () => Date.now() < closeTime;
  const card = element('article', '', 'panel headline-pick');
  card.id = id;
  card.classList.toggle('shared-pick', id === openedId);
  const heading = element('h3', question);
  heading.id = `${id}-question`;
  card.setAttribute('aria-labelledby', heading.id);
  const shared = id === openedId && sharedSide ? element('p', `Shared pick: ${sideLabels[sharedSide]}`, 'headline-shared') : null;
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
        try { localStorage.setItem(storagePrefix + id, side); } catch { /* Device storage is optional. */ }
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
  card.append(element('p', category, 'headline-category'), heading);
  if (shared) card.append(shared);
  card.append(deadline, options, actions, resolution);

  function update() {
    const open = isOpen();
    const side = pick;
    deadline.textContent = open ? `Picks close ${dateFormat.format(closeTime)}` : 'Picks closed. Check the official source for the outcome.';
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
  }
  update();
  return { card, update };
}

let opened = headlines.find(headline => headline.id === openedId);
const topic = url.searchParams.get('topic');
if (!opened && openedId && topic && topic.length <= 1_600) {
  try {
    const candidate = await communityTopic(JSON.parse(topic));
    if (candidate.id === openedId) opened = candidate;
  } catch { /* Invalid shared terms leave the regular board available. */ }
}
if (openedId && !opened) status.textContent = 'This pick link is invalid.';
const cards = (opened ? [opened, ...headlines.filter(headline => headline !== opened)] : headlines).map(pickCard);
board.replaceChildren(...cards.map(({ card }) => card));
window.setInterval(() => { for (const { update } of cards) update(); }, 15_000);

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
