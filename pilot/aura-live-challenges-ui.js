import { liveChallengeFeed, liveChallenges, readLiveChallenge } from './aura-live-challenges.js';

const slotLabel = new Intl.NumberFormat('en-US');

function element(tag, text, className) {
  const node = document.createElement(tag);
  node.textContent = text;
  if (className) node.className = className;
  return node;
}

export function mountLiveChallenges(onDraft) {
  const grid = document.getElementById('challenge-grid');
  const status = document.getElementById('challenge-status');
  const shareStatus = document.getElementById('challenge-share-status');
  const shareLink = document.getElementById('challenge-share-link');
  const location = new URL(window.location.href);
  const requested = location.searchParams.get('challenge');
  const shared = readLiveChallenge(requested);
  let lastRender;
  let pending;

  function card(challenge, state) {
    const { id, minimumTransactions, acceptBy, cutoff } = challenge;
    const article = element('article', '', 'panel market-card live-challenge');
    article.id = id;
    article.classList.toggle('shared-challenge', shared?.id === id);
    const title = `Will the first finalized block have ${minimumTransactions}+ transactions?`;
    const draft = element('button', 'Draft test wager', 'button primary');
    draft.type = 'button';
    draft.disabled = state !== 'Open for drafts';
    draft.addEventListener('click', () => onDraft(challenge));

    const link = new URL('/markets/', location.origin);
    link.searchParams.set('challenge', id);
    link.hash = 'challenges';
    const share = element('button', 'Share', 'button quiet');
    share.type = 'button';
    share.setAttribute('aria-label', `Share the ${minimumTransactions}-transaction challenge`);
    share.addEventListener('click', async () => {
      shareLink.hidden = true;
      shareStatus.textContent = '';
      try {
        if (navigator.share) await navigator.share({ title: 'Foundra Aura devnet challenge', text: title, url: link.href });
        else {
          await navigator.clipboard.writeText(link.href);
          shareStatus.textContent = 'Challenge link copied.';
        }
      } catch (error) {
        if (error.name === 'AbortError') return;
        shareLink.value = link.href;
        shareLink.hidden = false;
        shareLink.focus();
        shareLink.select();
        shareStatus.textContent = 'Copy the selected challenge link.';
      }
    });
    const post = element('a', 'Post on X', 'button quiet');
    const composer = new URL('https://x.com/intent/tweet');
    composer.search = new URLSearchParams({ text: `${title} Pick a friend and take the other side on Aura devnet.`, url: link.href });
    post.href = composer.href;
    post.target = '_blank';
    post.rel = 'noopener noreferrer';

    const actions = element('div', '', 'controls');
    actions.append(draft, share, post);
    article.append(element('span', state, 'market-category'), element('h3', title),
      element('p', `Fund before slot ${slotLabel.format(acceptBy)} · Observe from ${slotLabel.format(cutoff)}`, 'market-source'), actions);
    return article;
  }

  function render(slot, fresh) {
    const active = liveChallenges(slot);
    const hasShared = active.some(challenge => challenge.id === shared?.id);
    const key = [active[0]?.cutoff, fresh, hasShared].join('/');
    const minutes = active.length ? Math.ceil((active[0].acceptBy - slot) * 0.4 / 60) : 0;
    const fundingTime = minutes > 1 ? `about ${minutes} minutes` : 'about a minute or less';
    status.textContent = fresh ? `Finalized devnet slot ${slotLabel.format(slot)} · Funding closes in ${fundingTime}` :
      active.length ? 'Devnet slot data is stale. Drafting is paused.' : 'Devnet slot data is unavailable.';
    if (requested && !shared) status.textContent += ' This challenge link is invalid.';
    if (key === lastRender) return;
    lastRender = key;
    const cards = active.map(challenge => card(challenge, fresh ? 'Open for drafts' : 'Awaiting devnet'));
    if (shared && hasShared) cards.sort((a, b) => Number(b.id === shared.id) - Number(a.id === shared.id));
    if (shared && !hasShared) cards.unshift(card(shared,
      fresh && shared.acceptBy <= slot ? 'Closed to new wagers' : 'Awaiting devnet'));
    grid.replaceChildren(...cards);
  }

  async function refresh() {
    try {
      const response = await fetch('/api/aura-challenges', { signal: AbortSignal.timeout(14_000) });
      const feed = await response.json();
      const valid = response.ok && feed.format === liveChallengeFeed && feed.network === 'solana:devnet';
      render(valid ? feed.finalizedSlot : null, valid && feed.status === 'fresh');
    } catch {
      render(null, false);
    }
  }

  function update() {
    pending ??= refresh().finally(() => { pending = undefined; });
  }
  document.getElementById('challenge-refresh').addEventListener('click', update);
  document.addEventListener('visibilitychange', () => { if (!document.hidden) update(); });
  setInterval(() => { if (!document.hidden) update(); }, 30_000);
  update();
}
