import { ANCHOR, BLOCK_FEED, PROGRAM, RECEIPT_SIZE, RECORD_SIZE, SYSTEM, compileFunding, compileReceiptPublication,
  compileTerminal, decodeRecord, hex, observationReceiptDigest, readOpening, requireSignature, requireValue, same,
  toBase64 } from './direct-wire.js';

export const DEVNET_RPC = 'https://api.devnet.solana.com';
export const DEVNET_GENESIS = 'EtWTRABZaYq6iMfeYKouRu166VU2xqa1wcaWoxPkrZBG';
const CONFIRMED = 'confirmed';
const FINALIZED = 'finalized';

function integer(value, name) {
  requireValue(Number.isSafeInteger(value) && value >= 0, 'Invalid devnet ' + name + '.');
  return value;
}

export function createDevnetRequest() {
  let id = 0;
  let nextRequest = 0;
  return async (method, params = []) => {
    const now = Date.now();
    const start = Math.max(now, nextRequest);
    nextRequest = start + 450;
    if (start > now) await new Promise(resolve => setTimeout(resolve, start - now));
    const requestId = ++id;
    const response = await fetch(DEVNET_RPC, { method: 'POST', mode: 'cors', credentials: 'omit', redirect: 'error',
      headers: { 'content-type': 'application/json' }, body: JSON.stringify({ jsonrpc: '2.0', id: requestId, method, params }),
      signal: AbortSignal.timeout(12_000) });
    requireValue(response.ok, response.status === 429 ? 'The public devnet RPC is busy. Try again shortly.' :
      'Devnet returned HTTP ' + response.status + '.');
    const payload = await response.json();
    requireValue(payload?.id === requestId && Object.hasOwn(payload, 'result'),
      payload?.error?.message ?? 'Devnet returned an invalid response.');
    return payload.result;
  };
}

function bytesOf(account) {
  requireValue(account?.data?.[1] === 'base64', 'The account data is unavailable.');
  return Uint8Array.from(atob(account.data[0]), ch => ch.charCodeAt(0));
}

function recordState(account) {
  requireValue(account && !account.executable && account.owner === PROGRAM,
    'The address does not contain a funded Aura challenge.');
  const state = decodeRecord(bytesOf(account));
  requireValue(state.anchorProgram === ANCHOR, 'The challenge uses a different Receipt Anchor deployment.');
  return state;
}

function receiptFor(account, publisher) {
  if (!account || account.executable || account.owner !== ANCHOR || account.data?.[1] !== 'base64') return null;
  const bytes = bytesOf(account);
  if (bytes.length !== Number(RECEIPT_SIZE) || new DataView(bytes.buffer).getBigUint64(0, true) !== 1n ||
      globalThis.solanaWeb3.getAddressDecoder().decode(bytes.subarray(8, 40)) !== publisher) return null;
  return bytes.subarray(40, 72);
}

function publisherSource(challenge, publisher) {
  const { observation, sources } = challenge.terms;
  requireValue(observation?.feed === BLOCK_FEED && observation.unit === 'transactions',
    'This challenge uses a different evidence source.');
  const index = sources.findIndex(source => source.publisher === publisher);
  requireValue(index >= 0, 'This wallet is not a publisher for the challenge.');
  return { index, receipt: sources[index].receipt };
}

function availableReceipt(account) {
  return !account || (!account.executable && account.owner === SYSTEM && account.data?.[1] === 'base64' &&
    account.data[0] === '');
}

function publicationPlan(account, rent) {
  requireValue(availableReceipt(account), 'The committed receipt account is already in use.');
  const balance = account ? BigInt(integer(account.lamports, 'receipt balance')) : 0n;
  return { existing: Boolean(account), topUp: balance < rent ? rent - balance : 0n };
}

export function createDirectChain(request = createDevnetRequest()) {
  const sdk = globalThis.solanaWeb3;
  let network;

  async function rpc(method, params) {
    network ??= Promise.resolve().then(() => request('getGenesisHash', [])).then(genesis => {
      requireValue(genesis === DEVNET_GENESIS, 'The RPC must identify as Solana devnet.');
    }).catch(error => {
      network = undefined;
      throw error;
    });
    await network;
    return request(method, params);
  }

  async function snapshot(challenge, commitment) {
    const addresses = [challenge.terms.record, ...challenge.terms.sources.map(source => source.receipt)];
    const { context, value } = await rpc('getMultipleAccounts', [addresses, { encoding: 'base64', commitment }]);
    requireValue(value.length === addresses.length, 'Devnet returned an incomplete challenge snapshot.');
    return { slot: integer(context.slot, 'slot'), record: value[0], receipts: value.slice(1) };
  }

  function requireOpen(challenge, view) {
    requireValue(view.record === null, 'This challenge has already been opened.');
    requireValue(BigInt(view.slot) < BigInt(challenge.terms.acceptBy), 'The invitation has expired.');
    requireValue(view.receipts.every(receipt => !receipt || (receipt.data?.[1] === 'base64' && receipt.data[0] === '')),
      'An evidence receipt already contains data.');
  }

  function checkedState(challenge, account) {
    const state = recordState(account);
    requireValue(state.challengeHash === challenge.challengeHash && state.ruleDigest === challenge.ruleDigest,
      'Finalized account terms differ from the reviewed challenge.');
    return state;
  }

  async function lifetimeAt(slot) {
    const { value } = await rpc('getLatestBlockhash', [{ commitment: CONFIRMED, minContextSlot: slot }]);
    return { blockhash: sdk.blockhash(value.blockhash), lastValidBlockHeight: BigInt(integer(value.lastValidBlockHeight, 'block height')) };
  }

  async function send(tx, slot) {
    sdk.assertIsFullySignedTransaction(tx);
    const wire = sdk.getBase64EncodedWireTransaction(tx);
    const signature = sdk.getSignatureFromTransaction(tx);
    const submitted = await rpc('sendTransaction', [wire, { encoding: 'base64', skipPreflight: false,
      preflightCommitment: CONFIRMED, minContextSlot: slot, maxRetries: 2 }]);
    requireValue(submitted === signature, 'Devnet returned an unexpected signature.');
    return { signature };
  }

  async function blockObservation(cutoff) {
    const start = integer(Number(cutoff), 'cutoff slot');
    const end = integer(start + 63, 'window end');
    const finalized = integer(await rpc('getSlot', [{ commitment: FINALIZED }]), 'finalized slot');
    requireValue(finalized >= end, 'The 64-slot observation window is still finalizing.');
    const slots = await rpc('getBlocks', [start, end, { commitment: FINALIZED, minContextSlot: end }]);
    requireValue(Array.isArray(slots) && slots.length > 0 && slots.every((value, i) =>
      Number.isSafeInteger(value) && value >= start && value <= end && (!i || value > slots[i - 1])),
    'The RPC did not return a usable finalized block list.');
    const block = await rpc('getBlock', [slots[0], { commitment: FINALIZED, encoding: 'json',
      transactionDetails: 'signatures', rewards: false, maxSupportedTransactionVersion: 0 }]);
    requireValue(block && Number.isSafeInteger(block.parentSlot) && block.parentSlot >= 0 && block.parentSlot < start &&
      Array.isArray(block.signatures) && new Set(block.signatures).size === block.signatures.length &&
      block.signatures.every(signature => sdk.isSignature(signature)), 'The first block or its transaction list could not be verified.');
    return { count: BigInt(block.signatures.length), blockSlot: slots[0], blockhash: sdk.blockhash(block.blockhash) };
  }

  function publicationWindow(challenge, view) {
    requireValue(checkedState(challenge, view.record).state === 'funded' &&
      BigInt(view.slot) < BigInt(challenge.terms.resolveBy), 'Reporting has closed for this challenge.');
    requireValue(BigInt(view.slot) >= BigInt(challenge.terms.cutoff) + 63n,
      'The 64-slot observation window is still finalizing.');
  }

  return {
    async clock() {
      return { slot: String(integer(await rpc('getSlot', [{ commitment: CONFIRMED }]), 'slot')) };
    },

    async status(challenge) {
      const view = await snapshot(challenge, FINALIZED);
      const state = view.record ? checkedState(challenge, view.record) : {
        state: BigInt(view.slot) < BigInt(challenge.terms.acceptBy) ? 'awaiting-approval' : 'invite-expired',
      };
      const ready = view.receipts.map((receipt, i) => Boolean(receiptFor(receipt, challenge.terms.sources[i].publisher)));
      return { ...state, slot: String(view.slot), receiptCount: ready.filter(Boolean).length,
        challengeHash: challenge.challengeHash };
    },

    async recover(record, opening) {
      const { value } = await rpc('getAccountInfo', [sdk.address(record), { commitment: FINALIZED, encoding: 'base64' }]);
      const state = recordState(value);
      const transaction = async id => {
        const tx = await rpc('getTransaction', [sdk.signature(id),
          { commitment: FINALIZED, encoding: 'json', maxSupportedTransactionVersion: 0 }]);
        requireValue(tx?.transaction?.signatures?.[0] === id, 'The finalized opening transaction is unavailable.');
        return readOpening(record, tx, state);
      };
      if (opening) return transaction(opening);
      const history = await rpc('getSignaturesForAddress', [record, { commitment: FINALIZED, limit: 16 }]);
      for (const entry of history.slice().reverse()) {
        if (entry.err || BigInt(entry.slot) >= BigInt(state.acceptBy)) continue;
        try {
          return await transaction(entry.signature);
        } catch {
          continue;
        }
      }
      throw new Error('The opening was unavailable in recent RPC history. Open a record link that includes its funding signature.');
    },

    async publisherStatus(challenge, publisher) {
      const { index, receipt } = publisherSource(challenge, publisher);
      const view = await snapshot(challenge, FINALIZED);
      const state = checkedState(challenge, view.record);
      const bytes = receiptFor(view.receipts[index], publisher);
      const phase = bytes ? 'anchored' :
        state.state !== 'funded' || BigInt(view.slot) >= BigInt(challenge.terms.resolveBy) ? 'closed' :
        !availableReceipt(view.receipts[index]) ? 'unavailable' :
        BigInt(view.slot) < BigInt(challenge.terms.cutoff) + 63n ? 'waiting' : 'ready';
      return { receipt, slot: view.slot, phase, digest: bytes ? hex(bytes) : null };
    },

    async verifyPublication(challenge, digest) {
      const observation = await blockObservation(challenge.terms.cutoff);
      return { observation, matches: hex(await observationReceiptDigest(challenge, observation.count)) === digest };
    },

    async pendingPublication(lifetime) {
      const { value } = await rpc('isBlockhashValid', [lifetime.blockhash, { commitment: CONFIRMED }]);
      return value === true;
    },

    async quotePublication(challenge, publisher, cap) {
      const { index, receipt } = publisherSource(challenge, publisher);
      const view = await snapshot(challenge, FINALIZED);
      publicationWindow(challenge, view);
      requireValue(availableReceipt(view.receipts[index]), 'The committed receipt account is already in use.');
      const observation = await blockObservation(challenge.terms.cutoff);
      const digest = await observationReceiptDigest(challenge, observation.count);
      const rent = BigInt(integer(await rpc('getMinimumBalanceForRentExemption',
        [Number(RECEIPT_SIZE), { commitment: CONFIRMED }]), 'receipt rent'));
      const plan = publicationPlan(view.receipts[index], rent);
      const lifetime = await lifetimeAt(view.slot);
      const tx = compileReceiptPublication(publisher, receipt, digest, plan.topUp, plan.existing, lifetime);
      const { value } = await rpc('getFeeForMessage', [toBase64(tx.messageBytes),
        { commitment: CONFIRMED, minContextSlot: view.slot }]);
      const fee = BigInt(integer(value, 'publisher fee'));
      requireValue(plan.topUp + fee <= cap, 'The receipt deposit and network fee exceed your test SOL limit.');
      return { challengeHash: challenge.challengeHash, publisher, receipt, observation, digest: hex(digest),
        rent, ...plan, fee, lifetime };
    },

    async publish(challenge, quote, record, cap, sign, beforeSend) {
      const { publisher, receipt, observation, lifetime } = quote;
      const { index, receipt: committed } = publisherSource(challenge, publisher);
      requireValue(quote.challengeHash === challenge.challengeHash && receipt === committed,
        'This report quote belongs to a different challenge.');
      requireValue(record?.address === receipt && record.purpose === 'publisher-receipt' && record.publisher === publisher,
        'Open the browser profile that prepared this receipt address.');
      requireValue(quote.topUp + quote.fee <= cap, 'The receipt deposit and network fee exceed your test SOL limit.');
      const view = await snapshot(challenge, CONFIRMED);
      publicationWindow(challenge, view);
      const plan = publicationPlan(view.receipts[index], quote.rent);
      requireValue(plan.existing === quote.existing && plan.topUp === quote.topUp,
        'The receipt balance changed. Review a fresh report before signing.');
      const { value } = await rpc('isBlockhashValid', [lifetime.blockhash,
        { commitment: CONFIRMED, minContextSlot: view.slot }]);
      requireValue(value, 'This report quote expired. Review a fresh report before signing.');
      const digest = await observationReceiptDigest(challenge, observation.count);
      requireValue(hex(digest) === quote.digest, 'The report differs from the reviewed digest.');
      const tx = compileReceiptPublication(publisher, receipt, digest, plan.topUp, plan.existing, lifetime);
      const signature = new Uint8Array(await crypto.subtle.sign('Ed25519', record.key, tx.messageBytes));
      await requireSignature(tx, receipt, signature);
      const partial = { ...tx, signatures: { ...tx.signatures, [receipt]: signature } };
      const signed = await sign(partial, publisher);
      requireValue(same(tx.messageBytes, signed.messageBytes) && same(signature, signed.signatures[receipt] ?? []),
        'The wallet changed the reviewed report.');
      await requireSignature(signed, publisher, signed.signatures[publisher]);
      const latest = await snapshot(challenge, CONFIRMED);
      publicationWindow(challenge, latest);
      const latestPlan = publicationPlan(latest.receipts[index], quote.rent);
      requireValue(latestPlan.existing === plan.existing && latestPlan.topUp === plan.topUp,
        'The receipt balance changed during signing. Review a fresh report.');
      beforeSend?.(sdk.getSignatureFromTransaction(signed));
      return send(signed, latest.slot);
    },

    async quote(challenge) {
      const view = await snapshot(challenge, CONFIRMED);
      requireOpen(challenge, view);
      const rent = integer(await rpc('getMinimumBalanceForRentExemption', [Number(RECORD_SIZE), { commitment: CONFIRMED }]), 'rent');
      const lifetime = await lifetimeAt(view.slot);
      const quote = { challengeHash: challenge.challengeHash, observationNote: true, rentLamports: String(rent),
        blockhash: lifetime.blockhash, lastValidBlockHeight: String(lifetime.lastValidBlockHeight) };
      const expected = compileFunding(challenge, quote);
      const { value } = await rpc('getFeeForMessage', [toBase64(expected.messageBytes),
        { commitment: CONFIRMED, minContextSlot: view.slot }]);
      return { ...quote, feeLamports: String(integer(value, 'funding fee')) };
    },

    async fund(challenge, quote, tx) {
      const expected = compileFunding(challenge, quote);
      requireValue(same(tx.messageBytes, expected.messageBytes) &&
        Object.keys(expected.signatures).join(',') === Object.keys(tx.signatures).join(','),
      'Funding changed the reviewed challenge.');
      for (const signer of Object.keys(expected.signatures)) await requireSignature(tx, signer, tx.signatures[signer]);
      const view = await snapshot(challenge, CONFIRMED);
      requireOpen(challenge, view);
      const { value } = await rpc('isBlockhashValid', [quote.blockhash, { commitment: CONFIRMED, minContextSlot: view.slot }]);
      requireValue(value, 'The funding approval expired. Ask the Yes wallet to renew it.');
      return send(tx, view.slot);
    },

    async terminal(challenge, payer, mode, sign) {
      requireValue(mode === 'refund' || mode === 'settle', 'Unknown challenge action.');
      const view = await snapshot(challenge, CONFIRMED);
      requireValue(checkedState(challenge, view.record).state === 'funded', 'This challenge has already finished.');
      const { cutoff, resolveBy, observation, sources } = challenge.terms;
      let count = null;
      if (mode === 'refund') {
        requireValue(BigInt(view.slot) >= BigInt(resolveBy), 'The refund deadline has not arrived.');
      } else {
        requireValue(BigInt(view.slot) >= BigInt(cutoff) && BigInt(view.slot) < BigInt(resolveBy), 'Settlement is outside its window.');
        requireValue(observation?.feed === BLOCK_FEED && observation.unit === 'transactions',
          'This observation must be settled from its original signed report bounds.');
        ({ count } = await blockObservation(cutoff));
        const digest = await observationReceiptDigest(challenge, count);
        requireValue(sources.every((source, i) => {
          const receipt = receiptFor(view.receipts[i], source.publisher);
          return receipt && same(receipt, digest);
        }), 'The three committed receipts must match the finalized block count.');
      }
      const tx = compileTerminal(challenge, payer, await lifetimeAt(view.slot), count);
      const signed = await sign(tx, payer);
      requireValue(same(tx.messageBytes, signed.messageBytes), 'The wallet changed the challenge action.');
      await requireSignature(signed, payer, signed.signatures[payer]);
      return send(signed, view.slot);
    },
  };
}
