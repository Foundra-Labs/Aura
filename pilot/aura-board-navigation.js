import { readWalletRequestLink } from './aura-wallet-request-link.mjs';

const views = [...document.querySelectorAll('[data-board-view]')];
const links = [...document.querySelectorAll('[data-board-link]')];
let activeView;

function readLocation() {
  const url = new URL(location.href);
  const fragment = url.hash.slice(1);
  const target = document.getElementById(fragment);
  const targetView = target?.closest('[data-board-view]')?.dataset.boardView;
  if (targetView) return { view: targetView, target };
  if (new URLSearchParams(fragment).has('invite')) return { view: 'devnet' };
  const walletLink = readWalletRequestLink(url, location.origin);
  if (walletLink) return { view: 'devnet', target: document.getElementById(walletLink.kind === 'request' ? 'wallet-address' : 'create') };
  if (['top', 'main-content'].includes(fragment)) return { view: activeView ?? 'picks', target };
  if (url.searchParams.has('market')) return { view: 'evidence' };
  if (url.searchParams.has('challenge') || url.searchParams.has('event')) return { view: 'devnet' };
  return { view: 'picks' };
}

function syncView(jump = false) {
  const { view, target } = readLocation();
  const changed = view !== activeView;
  activeView = view;
  for (const panel of views) panel.hidden = panel.dataset.boardView !== view;
  for (const link of links) {
    if (link.dataset.boardLink === view) link.setAttribute('aria-current', 'page');
    else link.removeAttribute('aria-current');
  }
  document.title = ({ picks: 'Prediction board', evidence: 'Evidence', devnet: 'Devnet lab' })[view] + ' | Aura';
  if (!target) return;
  for (let parent = target.parentElement; parent; parent = parent.parentElement) {
    if (parent instanceof HTMLDetailsElement) parent.open = true;
  }
  if (changed || jump) requestAnimationFrame(() => {
    if (activeView !== view) return;
    target.scrollIntoView({ block: 'start' });
    if (jump && target.id === 'main-content') target.focus({ preventScroll: true });
    if (jump && changed && ['picks', 'evidence', 'devnet'].includes(target.id)) {
      target.querySelector('h1')?.focus({ preventScroll: true });
    }
  });
}

syncView();
window.addEventListener('hashchange', () => syncView(true));
