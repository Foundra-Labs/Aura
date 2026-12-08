const panel = document.getElementById('aura-link-identity');
const connect = document.getElementById('aura-link-connect');
const connected = document.getElementById('aura-link-connected');
const disconnect = document.getElementById('aura-link-disconnect');
const feedback = document.getElementById('aura-link-feedback');
let expiry;

function notice(message = '') {
  feedback.textContent = message;
  feedback.hidden = !message;
}

function showConnection(expiresAt) {
  clearTimeout(expiry);
  const remaining = expiresAt - Date.now();
  connect.hidden = remaining > 0;
  connected.hidden = !connect.hidden;
  if (remaining > 0) expiry = setTimeout(() => showConnection(0), Math.min(remaining, 300_000));
}

async function refresh() {
  try {
    const response = await fetch('/api/link/session', { cache: 'no-store' });
    if (!response.ok) throw new Error('Unable to read LINK session.');
    const session = await response.json();
    if (session?.enabled === true && typeof session.connected === 'boolean' &&
      (!session.connected || Number.isSafeInteger(session.expiresAt))) {
      showConnection(session.connected ? session.expiresAt : 0);
      panel.hidden = false;
      return;
    }
  } catch { /* An unavailable LINK endpoint leaves the identity panel hidden. */ }
  panel.hidden = true;
}

disconnect.addEventListener('click', async () => {
  disconnect.disabled = true;
  notice();
  try {
    const response = await fetch('/api/link/disconnect', { method: 'POST', cache: 'no-store' });
    if (!response.ok) throw new Error('Unable to disconnect LINK.');
    await refresh();
    notice('LINK disconnected from Aura.');
    if (!panel.hidden && !connect.hidden) connect.focus();
  } catch {
    notice('Unable to disconnect LINK. Try again.');
  } finally {
    disconnect.disabled = false;
  }
});

const url = new URL(location.href);
const result = url.searchParams.get('link');
if (result === 'declined' || result === 'unavailable') {
  url.searchParams.delete('link');
  history.replaceState(history.state, '', url);
  notice(result === 'declined' ? 'LINK connection declined.' : 'LINK could not connect. Try again.');
}
await refresh();
