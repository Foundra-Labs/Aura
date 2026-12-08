import { CHAIN, signInWallet } from './direct-wire.js';

export function createWalletAccess(onChange) {
  const button = document.getElementById('wallet-button');
  const dialog = document.getElementById('wallet-dialog');
  const list = document.getElementById('wallet-list');
  const notice = document.getElementById('wallet-error');
  const registry = new Set();
  const devnetAccount = accounts => accounts.find(item => item.chains?.includes(CHAIN));
  let wallet;
  let account;
  let unlisten;

  function changed(value) {
    account = value;
    button.textContent = value ? value.address.slice(0, 6) + '…' + value.address.slice(-5) : 'Connect wallet';
    onChange();
  }

  function option(label, select) {
    const item = document.createElement('button');
    item.type = 'button';
    item.className = 'button quiet';
    item.textContent = label;
    item.addEventListener('click', async () => {
      notice.hidden = true;
      for (const action of list.querySelectorAll('button')) action.disabled = true;
      try {
        await select();
        dialog.close();
      } catch (error) {
        notice.textContent = error.message;
        notice.classList.add('error');
        notice.hidden = false;
      } finally {
        for (const action of list.querySelectorAll('button')) action.disabled = false;
      }
    });
    return item;
  }

  function render() {
    const compatible = [...registry].filter(item => item.features?.['standard:connect'] &&
      item.features?.['solana:signTransaction']?.supportedTransactionVersions?.includes(0));
    list.replaceChildren(...compatible.map(item => option(item.name, async () => {
      const response = await item.features['standard:connect'].connect();
      const selected = devnetAccount(response.accounts);
      if (!selected) throw new Error('Enable Solana devnet in this wallet and reconnect.');
      unlisten?.();
      wallet = item;
      changed(selected);
      unlisten = item.features['standard:events']?.on('change', change => {
        if (change.accounts) changed(devnetAccount(change.accounts));
      });
    })));
    if (!compatible.length) {
      const message = document.createElement('p');
      message.className = 'muted';
      message.textContent = 'No compatible wallet was detected in this browser.';
      list.append(message);
    }
    if (account) list.append(option('Disconnect', async () => {
      await wallet.features['standard:disconnect']?.disconnect();
      unlisten?.();
      unlisten = undefined;
      wallet = undefined;
      changed(undefined);
    }));
  }

  const api = {
    register(...wallets) {
      wallets.forEach(item => registry.add(item));
      if (dialog.open) render();
      return () => {
        wallets.forEach(item => registry.delete(item));
        if (dialog.open) render();
      };
    },
  };
  function prompt() {
    notice.hidden = true;
    render();
    if (!dialog.open) dialog.showModal();
  }
  button.addEventListener('click', prompt);
  document.getElementById('wallet-close').addEventListener('click', () => dialog.close());
  window.addEventListener('wallet-standard:register-wallet', event => event.detail(api));
  window.dispatchEvent(new CustomEvent('wallet-standard:app-ready', { detail: api }));
  return {
    get account() { return account; },
    prompt,
    sign(tx, signer) {
      if (!wallet) throw new Error('Connect your Solana devnet wallet.');
      return signInWallet(wallet, account, tx, signer);
    },
  };
}

let records;
export async function useRecord(address, save) {
  records ??= new Promise((resolve, reject) => {
    const open = indexedDB.open('aura-direct-records', 1);
    open.onupgradeneeded = () => open.result.createObjectStore('record', { keyPath: 'address' });
    open.onsuccess = () => resolve(open.result);
    open.onerror = () => reject(open.error);
  }).catch(error => {
    records = undefined;
    throw error;
  });
  const db = await records;
  return new Promise((resolve, reject) => {
    const transaction = db.transaction('record', save ? 'readwrite' : 'readonly');
    const store = transaction.objectStore('record');
    const request = save ? store.put(save) : store.get(address);
    transaction.oncomplete = () => resolve(request.result);
    transaction.onerror = () => reject(transaction.error);
    transaction.onabort = () => reject(transaction.error);
  });
}
