import assert from 'node:assert/strict';
import { createHash } from 'node:crypto';
import * as sdk from '@solana/kit';
import { AURA_PROOF_MARKET_SIZE, createAuraProofMarketCodec, verifyAuraProgram } from '../aura-proof-market-codec.mjs';
import { marketTerms, readBlockTerms, templates } from '../pilot/aura-market-catalog.js';
import { PROOF_MARKET_BINARY_SHA256, PROOF_MARKET_PROGRAM } from '../pilot/aura-market-deployment.js';
import { createPacedDevnetRpc, noteDevnetRateLimit, withPacedDevnetRequest } from './aura-hosted-devnet-rpc.mjs';

const origin = 'https://markets.foundraaura.com';
const desk = origin + '/markets/';
const devnet = 'https://api.devnet.solana.com/';
const genesis = 'EtWTRABZaYq6iMfeYKouRu166VU2xqa1wcaWoxPkrZBG';
const program = PROOF_MARKET_PROGRAM;
const binaryHash = PROOF_MARKET_BINARY_SHA256;
const codec = createAuraProofMarketCodec(sdk);
const decoder = sdk.getTransactionDecoder();
const messageDecoder = sdk.getCompiledTransactionMessageDecoder();
const readMethods = new Set([
  'getAccountInfo', 'getBlock', 'getBlockHeight', 'getBlocks', 'getFeeForMessage', 'getGenesisHash',
  'getLatestBlockhash', 'getMinimumBalanceForRentExemption', 'getSignatureStatuses', 'getSlot', 'isBlockhashValid',
]);
const args = { commitment: 'finalized' };
const timeout = () => ({ abortSignal: AbortSignal.timeout(12_000) });
const hash = data => createHash('sha256').update(data).digest('hex');
const bytesEqual = (left, right) => Buffer.from(left).equals(Buffer.from(right));

export class InviteBlockhashTooOld extends Error {
  constructor({ blockhash, expiresAtBlockHeight }, observedBlockHeight) {
    super('The exact invitation blockhash has insufficient lifetime for submission.');
    this.name = 'InviteBlockhashTooOld';
    this.blockhash = blockhash;
    this.expiresAtBlockHeight = expiresAtBlockHeight;
    this.observedBlockHeight = observedBlockHeight;
  }
}

function amount(value) {
  assert.ok((typeof value === 'string' && /^(0|[1-9][0-9]{0,19})$/.test(value)) ||
    typeof value === 'bigint', 'Expected an exact decimal lamport or slot amount.');
  const exact = BigInt(value);
  assert.ok(exact >= 0n && exact <= (1n << 64n) - 1n, 'Amount is outside u64.');
  return exact;
}

function budget(policy) {
  const traders = policy.traders.map(sdk.address);
  const publishers = policy.publishers.map(sdk.address);
  const relayer = sdk.address(policy.relayer);
  const roles = [...traders, ...publishers, relayer];
  assert.ok(traders.length >= 2 && publishers.length === 3 && new Set(roles).size === roles.length,
    'Use distinct approved trader, publisher and relayer wallets.');
  const limits = {
    stake: amount(policy.maxStakeLamports ?? 500_000n), rent: amount(policy.maxRentLamports ?? 3_500_000n),
    fee: amount(policy.maxFeeLamports ?? 20_000n), debit: amount(policy.maxRoleDebitLamports ?? 12_000_000n),
  };
  return { traders, publishers, relayer, limits };
}

function checkParticipants(market, policy) {
  assert.ok(market.yesWallet !== market.noWallet && policy.traders.includes(market.yesWallet) &&
    policy.traders.includes(market.noWallet), 'Only the approved pilot traders may fund this market.');
  assert.deepEqual(new Set(market.publishers), new Set(policy.publishers), 'Unexpected publisher roster.');
  const yesStake = amount(market.yesStake);
  const noStake = amount(market.noStake);
  assert.ok(yesStake > 0n && noStake > 0n && yesStake <= policy.limits.stake && noStake <= policy.limits.stake,
    'A stake exceeds its approved cap.');
}

function readWire(wire) {
  assert.ok(typeof wire === 'string' && wire.length <= 1644 && /^[A-Za-z0-9+/]+=*$/.test(wire),
    'Invalid wallet transaction encoding.');
  const tx = decoder.decode(Buffer.from(wire, 'base64'));
  assert.equal(sdk.getBase64EncodedWireTransaction(tx), wire, 'Noncanonical wallet transaction.');
  return tx;
}

async function deployment(rpc) {
  assert.equal(await rpc.getGenesisHash().send(timeout()), genesis, 'Expected Solana devnet RPC.');
  let deploymentSlot;
  await verifyAuraProgram(sdk, program, async address => {
    const { value, context } = await rpc.getAccountInfo(sdk.address(address), { ...args, encoding: 'base64' }).send(timeout());
    if (address !== program && value?.data?.[1] === 'base64') {
      const data = Buffer.from(value.data[0], 'base64');
      assert.ok(data.length > 45, 'The finalized ProgramData bytes are missing.');
      deploymentSlot = data.readBigUInt64LE(4);
      assert.ok(deploymentSlot <= BigInt(context.slot), 'The deployment is ahead of finalized RPC context.');
    }
    return value;
  }, binaryHash);
  return { program, deployedSha256: binaryHash, deploymentSlot };
}

async function readRecord(rpc, market) {
  const snapshot = await rpc.getAccountInfo(sdk.address(market), { ...args, encoding: 'base64' }).send(timeout());
  return codec.readAccount(program, market, snapshot.value);
}

async function sourceEvidence(rpc, record, terms) {
  const rule = readBlockTerms(terms);
  assert.ok(rule && hash(terms) === Buffer.from(record.termsHash).toString('hex'), 'Expected exact committed block terms.');
  const cutoff = Number(record.cutoff);
  const end = cutoff + 63;
  assert.ok(Number.isSafeInteger(end) && cutoff > 0, 'Invalid observation window.');
  assert.ok((await rpc.getSlot(args).send(timeout())) >= BigInt(end), 'Wait for the observation window to finalize.');
  const slots = (await rpc.getBlocks(BigInt(cutoff), BigInt(end),
    { commitment: 'finalized', minContextSlot: BigInt(end) }).send(timeout())).map(Number);
  assert.ok(slots.length && slots.every((slot, index) => Number.isSafeInteger(slot) &&
    slot >= cutoff && slot <= end && (!index || slot > slots[index - 1])), 'Invalid finalized block list.');
  const slot = slots[0];
  const block = await rpc.getBlock(BigInt(slot), { commitment: 'finalized', encoding: 'json',
    transactionDetails: 'signatures', rewards: false, maxSupportedTransactionVersion: 0 }).send(timeout());
  assert.ok(block && block.parentSlot >= 0 && block.parentSlot < cutoff && Array.isArray(block.signatures) &&
    new Set(block.signatures).size === block.signatures.length && block.signatures.every(sdk.isSignature),
  'The first finalized block or its signatures could not be verified.');
  const count = block.signatures.length;
  const verdict = count >= rule.minimumTransactions ? 'yes' : 'no';
  const document = JSON.stringify({ format: rule.format, cutoff, slot, parentSlot: Number(block.parentSlot),
    blockhash: sdk.blockhash(block.blockhash), signaturesSha256: hash(JSON.stringify(block.signatures)),
    count, minimumTransactions: rule.minimumTransactions, verdict });
  return { document, verdict, evidenceSha256: hash(document), slot, count };
}

async function deliverWithoutRedirect(route, pace = false, receive) {
  try {
    const forward = async () => {
      const response = await route.fetch({ maxRedirects: 0, maxRetries: 0, timeout: 18_000 });
      if (pace && response.status() === 429) noteDevnetRateLimit(response.headers()['retry-after']);
      return response;
    };
    const response = pace ? await withPacedDevnetRequest(forward) : await forward();
    if (await receive?.(response)) return;
    if (response.status() >= 300 && response.status() < 400) return route.abort();
    return route.fulfill({ response });
  } catch {
    return route.abort();
  }
}

export async function allowRoute(route, page, pending, onSendStatus) {
  const req = route.request();
  const url = new URL(req.url());
  if (url.origin === origin && ['GET', 'HEAD'].includes(req.method())) return deliverWithoutRedirect(route);
  if (url.href !== devnet) return route.abort();
  if (req.method() === 'OPTIONS') return deliverWithoutRedirect(route, true);
  if (req.method() !== 'POST') return route.abort();
  let body;
  try { body = req.postDataJSON(); } catch { return route.abort(); }
  if (body?.jsonrpc !== '2.0' || !Array.isArray(body.params)) return route.abort();
  if (readMethods.has(body.method)) return deliverWithoutRedirect(route, true);
  if (body.method !== 'sendTransaction' || !pending?.maySend || !pending.signedWire || pending.sent) return route.abort();
  const report = details => onSendStatus?.({ action: pending.action, market: pending.market, signature: pending.signature, ...details });
  const reject = async reason => {
    await report({ status: 'blocked-by-policy', reason });
    return route.abort();
  };
  if (body.params.length !== 2 || body.params[0] !== pending.signedWire) return reject('wire');
  const config = body.params[1];
  if (!config || config.encoding !== 'base64' || config.skipPreflight !== false ||
    config.preflightCommitment !== 'confirmed' || config.maxRetries !== 2 ||
    req.frame() !== page.mainFrame() || page.url() !== desk) return reject('scope');
  const minSlot = config.minContextSlot;
  if (minSlot === undefined ? Object.keys(config).length !== 4 :
    Object.keys(config).length !== 5 || !Number.isSafeInteger(minSlot) || minSlot < 0 ||
    BigInt(minSlot) > pending.latestVerifiedSlot + 64n) return reject('context');
  pending.sent = true;
  await report({ status: 'forwarding' });
  return deliverWithoutRedirect(route, true, async response => {
    const httpStatus = response.status();
    const details = { status: 'rpc-response', httpStatus };
    if (httpStatus === 200) {
      const payload = await response.json().catch(() => null);
      const code = payload?.error?.code;
      const error = payload?.error?.data?.err;
      const instruction = error?.InstructionError;
      if (Number.isSafeInteger(code)) details.rpcCode = code;
      if (['AccountNotFound', 'BlockhashNotFound', 'InsufficientFundsForFee', 'AlreadyProcessed'].includes(error)) details.preflightError = error;
      if (Array.isArray(instruction) && Number.isSafeInteger(instruction[0])) {
        details.instructionIndex = instruction[0];
        if (Number.isSafeInteger(instruction[1]?.Custom)) details.customInstructionError = instruction[1].Custom;
      }
      details.returnedExpectedSignature = payload?.jsonrpc === '2.0' && payload.id === body.id &&
        !Object.hasOwn(payload, 'error') && payload.result === pending.signature;
    }
    await report(details);
    if (pending.action === 'fund' && pending.dropFundingAcknowledgement && details.returnedExpectedSignature) {
      await route.abort('connectionreset');
      await report({ status: 'acknowledgement-dropped' });
      return true;
    }
  });
}

async function browserContext(browser) {
  const context = await browser.newContext({ serviceWorkers: 'block' });
  try {
    await context.routeWebSocket('**/*', socket => socket.close());
    return context;
  } catch (error) {
    await context.close();
    throw error;
  }
}

async function navigate(page) {
  const response = await page.goto(desk, { waitUntil: 'domcontentloaded', timeout: 30_000 });
  assert.ok(response?.ok() && page.url() === desk, 'Aura Markets did not load on its official origin.');
  await page.locator('#page-title').waitFor({ state: 'visible', timeout: 10_000 });
  await page.locator('#wallet-button').waitFor({ state: 'visible', timeout: 10_000 });
  const hosted = { origin, pathname: '/markets/', heading: await page.locator('#page-title').textContent() };
  const environment = await page.locator('.masthead-network').textContent();
  assert.ok(hosted.heading?.trim() && /Solana devnet.*Test SOL only/u.test(environment ?? ''),
    'The hosted desk does not declare Solana devnet and test SOL.');
  const runtime = await page.evaluateHandle(async ({ program, binaryHash }) => {
    const [market, catalog, deployment, devnet] = await Promise.all([
      import('/markets/aura-market-chain.js'), import('/markets/aura-market-catalog.js'),
      import('/markets/aura-market-deployment.js'), import('/direct/direct-chain.js'),
    ]);
    if (!globalThis.solanaWeb3 || deployment.PROOF_MARKET_PROGRAM !== program ||
      deployment.PROOF_MARKET_BINARY_SHA256 !== binaryHash) throw new Error('Hosted Aura deployment does not match the pin.');
    return { market, catalog, chain: market.createMarketChain(program, undefined, binaryHash),
      request: devnet.createDevnetRequest() };
  }, { program, binaryHash });
  return { hosted, runtime };
}

async function reviewInviteOnDesk(page, link, market) {
  await page.evaluate(link => {
    const input = document.querySelector('#incoming-invite');
    input.value = link;
    input.dispatchEvent(new Event('input', { bubbles: true }));
    input.form.requestSubmit(input.form.querySelector('button[type="submit"]'));
  }, link);
  await page.locator('#invite-review').waitFor({ state: 'visible', timeout: 25_000 });
  await page.locator('#accept-market').waitFor({ state: 'visible', timeout: 8_000 });
  assert.ok(await page.locator('#invite-document').textContent() === market.termsDocument,
    'The hosted invite review did not show the exact terms.');
  const review = await page.locator('#invite-commitments').textContent();
  assert.ok(review?.includes(market.yesWallet) && review.includes(market.noWallet),
    'The hosted invite review did not show both named traders.');
}

async function reopenProofOnDesk(page, snapshot, terms, evidence) {
  await page.locator('#audit-market').fill(snapshot.market);
  await page.locator('#audit-form button[type="submit"]').click();
  await page.locator('#audit-market-summary').waitFor({ state: 'visible', timeout: 25_000 });
  const status = await page.locator('#audit-result').textContent();
  assert.equal(status, snapshot.record.status.replaceAll('-', ' '), 'The hosted verifier showed a different settlement status.');
  if (!snapshot.checks.complete) return { status };
  await page.locator('#terms-file').setInputFiles({ name: 'terms.json', mimeType: 'application/json', buffer: Buffer.from(terms) });
  if (snapshot.checks.evidence === 'matched') {
    await page.locator('#evidence-file').setInputFiles({ name: 'evidence.json', mimeType: 'application/json', buffer: Buffer.from(evidence) });
  }
  const download = page.waitForEvent('download', { timeout: 12_000 });
  const [file] = await Promise.all([download, page.locator('#download-proof').click({ timeout: 10_000 })]);
  const stream = await file.createReadStream();
  const chunks = [];
  let size = 0;
  for await (const chunk of stream) {
    size += chunk.length;
    assert.ok(size <= 128 * 1024, 'The hosted proof bundle exceeds the supported size.');
    chunks.push(chunk);
  }
  const bundle = JSON.parse(Buffer.concat(chunks).toString('utf8'));
  assert.ok(bundle.format === 'foundra-aura/audit/v1' && bundle.program === program &&
    bundle.market === snapshot.market && bundle.finalizedSlot >= snapshot.finalizedSlot &&
    bundle.account?.owner === program && bundle.account.data?.[0] === snapshot.account.data?.[0] &&
    bundle.terms === Buffer.from(terms).toString('base64') &&
    bundle.evidence === (snapshot.checks.evidence === 'matched' ? Buffer.from(evidence).toString('base64') : null),
  'The downloaded proof did not match the finalized account and documents.');
  return { status, bundle };
}

async function browserNetwork(runtime) {
  const network = await runtime.evaluate(async ({ request }) => ({
    genesis: await request('getGenesisHash', []), finalizedSlot: await request('getSlot', [{ commitment: 'finalized' }]),
  }));
  assert.equal(network.genesis, genesis, 'The hosted desk did not reach Solana devnet.');
  assert.ok(Number.isSafeInteger(network.finalizedSlot) && network.finalizedSlot > 0, 'Missing finalized browser RPC slot.');
  return network.finalizedSlot;
}

export async function preflightHosted({ browser, rpc = createPacedDevnetRpc() }) {
  const deployed = await deployment(rpc);
  const context = await browserContext(browser);
  try {
    const page = await context.newPage();
    await context.route('**/*', route => allowRoute(route, page, null));
    const { hosted, runtime } = await navigate(page);
    return { deployment: deployed, hosted, finalizedSlot: await browserNetwork(runtime) };
  } finally {
    await context.close();
  }
}

function confirmInvite(link) {
  const url = new URL(link);
  assert.ok(url.origin === origin && url.pathname === '/markets/' && !url.search &&
    !url.username && !url.password && url.hash.startsWith('#invite='), 'Use the private invite from the official Aura desk.');
  const token = url.hash.slice('#invite='.length);
  assert.match(token, /^[A-Za-z0-9_-]{1,10000}$/u);
  return JSON.parse(Buffer.from(token, 'base64url').toString('utf8'));
}

async function marketFromInvite(invite, policy) {
  assert.equal(invite.format, 'foundra-aura/proof-market/v1', 'Unexpected invite version.');
  assert.equal(invite.program, program, 'Unexpected invite program.');
  assert.ok(typeof invite.termsDocument === 'string' && Buffer.byteLength(invite.termsDocument) <= 4000 &&
    readBlockTerms(invite.termsDocument), 'Expected a supported committed Solana activity rule.');
  assert.match(invite.nonce, /^[A-Za-z0-9+/]{43}=$/u);
  checkParticipants(invite, policy);
  const market = await codec.prepare({ ...invite, nonce: Buffer.from(invite.nonce, 'base64'),
    acceptBy: amount(invite.acceptBy), cutoff: amount(invite.cutoff), reportBy: amount(invite.reportBy),
    yesStake: amount(invite.yesStake), noStake: amount(invite.noStake) });
  assert.equal(market.market, invite.market, 'The invite address does not bind the approved terms.');
  return market;
}

function quoteAmounts(quote, policy, market) {
  assert.equal(quote.market, market, 'The quote belongs to another market.');
  const fee = amount(quote.fee);
  const rent = amount(quote.rent);
  assert.ok(fee <= policy.limits.fee && rent > 0n && rent <= policy.limits.rent, 'The quote exceeds the approved rent or fee cap.');
  return { fee, rent };
}

function compile(instruction, payer, blockhash) {
  return sdk.compileTransaction(sdk.pipe(sdk.createTransactionMessage({ version: 0 }),
    message => sdk.setTransactionMessageFeePayer(sdk.address(payer), message),
    message => sdk.setTransactionMessageLifetimeUsingBlockhash({ blockhash, lastValidBlockHeight: 1n }, message),
    message => sdk.appendTransactionMessageInstructions([instruction], message)));
}

async function verifyFundingApproval(approval, market, instruction) {
  const transaction = readWire(approval.transaction);
  const message = messageDecoder.decode(transaction.messageBytes);
  const blockhash = sdk.blockhash(message.lifetimeToken);
  assert.equal(blockhash, approval.quote.blockhash, 'The quoted blockhash differs from the signed invitation.');
  assert.ok(bytesEqual(transaction.messageBytes, compile(instruction, market.yesWallet, blockhash).messageBytes),
    'The signed invitation differs from the exact funding instruction.');
  assert.equal(transaction.signatures[market.noWallet], null, 'The No wallet has already signed this invitation.');
  const yesKey = await sdk.getPublicKeyFromAddress(market.yesWallet);
  assert.ok(transaction.signatures[market.yesWallet] &&
    await sdk.verifySignature(yesKey, transaction.signatures[market.yesWallet], transaction.messageBytes),
  'The Yes wallet approval is missing or invalid.');
  // The signed message commits to the blockhash. The height is supplied by the quote.
  return { blockhash, expiresAtBlockHeight: amount(approval.quote.lastValidBlockHeight) };
}

export async function openHostedSession({ browser, signer, kind, policy, rpc = createPacedDevnetRpc(), onSigned, onOfferStage, onSendStatus }) {
  const caps = budget(policy);
  const wallet = sdk.address(signer.address);
  assert.ok((kind === 'trader' && caps.traders.includes(wallet)) ||
    (kind === 'publisher' && caps.publishers.includes(wallet)) || (kind === 'relayer' && caps.relayer === wallet),
  'This wallet is not approved for the requested pilot role.');
  assert.equal(await rpc.getGenesisHash().send(timeout()), genesis, 'Expected Solana devnet RPC.');
  const publicKey = await sdk.getPublicKeyFromAddress(wallet);
  const context = await browserContext(browser);
  let page;
  let hosted;
  let runtime;
  let pending;
  let spent = 0n;

  function requireRole(role) {
    assert.equal(kind, role, 'This actor cannot perform that market action.');
    assert.ok(!pending, 'A market action is already in progress in this browser context.');
  }

  async function sign({ page: callingPage, frame }, wire, address) {
    assert.ok(callingPage === page && frame === page.mainFrame() && frame.url() === desk && page.url() === desk,
      'A signing request did not originate from the official hosted market page.');
    assert.equal(address, wallet, 'A signing request used a different wallet.');
    const expected = pending;
    assert.ok(expected && !expected.used, 'No one-time signing intent matches this request.');
    expected.used = true;
    if (expected.action === 'approve') onOfferStage?.('browser-binding');

    const tx = readWire(wire);
    const message = messageDecoder.decode(tx.messageBytes);
    assert.ok(message.version === 0 && message.instructions.length === 1 && !message.addressTableLookups?.length,
      'The pilot only signs a standalone Aura version-zero instruction.');
    assert.ok(expected.instruction.programAddress === program &&
      bytesEqual(tx.messageBytes, compile(expected.instruction, expected.payer, message.lifetimeToken).messageBytes),
    'The transaction differs from the independently assembled Aura action.');
    if (expected.action === 'approve') onOfferStage?.('canonical-message');
    if (expected.approval) {
      assert.equal(wire, expected.approval, 'The signed invitation message changed before funding.');
    } else {
      assert.ok(Object.values(tx.signatures).every(signature => signature === null), 'Unexpected prior wallet signature.');
    }
    assert.equal(tx.signatures[wallet], null, 'The selected wallet had already signed.');

    if (expected.action === 'approve') onOfferStage?.('deployment-check');
    await deployment(rpc);
    if (expected.action === 'approve') onOfferStage?.('recent-blockhash');
    const recent = await rpc.isBlockhashValid(message.lifetimeToken, { commitment: 'confirmed' }).send(timeout());
    if (expected.inviteLifetime && recent.value === false) {
      expected.expiredInvite = new InviteBlockhashTooOld(expected.inviteLifetime);
      throw expected.expiredInvite;
    }
    assert.equal(recent.value, true, 'The transaction blockhash is no longer valid.');
    if (expected.validBefore !== undefined) {
      const slot = await rpc.getSlot({ commitment: 'confirmed', minContextSlot: recent.context.slot }).send(timeout());
      assert.ok(slot < expected.validBefore, 'The authorized signing window has ended.');
    }
    const latest = await rpc.getLatestBlockhash({ commitment: 'confirmed', minContextSlot: recent.context.slot }).send(timeout());
    assert.ok(latest.context.slot >= recent.context.slot, 'The blockhash expiration estimate is behind the validated RPC context.');
    const expiresAtBlockHeight = expected.inviteLifetime?.expiresAtBlockHeight ?? latest.value.lastValidBlockHeight;
    const retireAfterBlockHeight = latest.value.lastValidBlockHeight > expiresAtBlockHeight
      ? latest.value.lastValidBlockHeight : expiresAtBlockHeight;
    if (expected.action === 'approve') onOfferStage?.('independent-fee-and-rent');
    const feeQuote = await rpc.getFeeForMessage(Buffer.from(tx.messageBytes).toString('base64'), { commitment: 'confirmed' }).send(timeout());
    assert.ok(feeQuote.value !== null, 'Devnet could not quote the exact transaction fee.');
    const fee = amount(feeQuote.value);
    assert.ok(fee <= caps.limits.fee, 'The exact transaction exceeds the fee cap.');
    if (expected.quotedFee !== undefined) assert.equal(fee, expected.quotedFee, 'The independently observed fee differs from the funding quote.');
    if (expected.rent !== undefined) {
      const rent = await rpc.getMinimumBalanceForRentExemption(BigInt(AURA_PROOF_MARKET_SIZE), { commitment: 'confirmed' }).send(timeout());
      assert.equal(amount(rent), expected.rent, 'The independently observed escrow deposit differs from the funding quote.');
    }
    const debit = expected.debit + (expected.payer === wallet ? fee : 0n);
    assert.ok(spent + debit <= caps.limits.debit, 'This role would exceed its cumulative debit cap.');
    if (expected.inviteLifetime) {
      const height = await rpc.getBlockHeight({ commitment: 'confirmed', minContextSlot: recent.context.slot }).send(timeout());
      if (height + 16n > expiresAtBlockHeight) {
        expected.expiredInvite = new InviteBlockhashTooOld(expected.inviteLifetime, height);
        throw expected.expiredInvite;
      }
    }
    spent += debit;

    if (expected.action === 'approve') onOfferStage?.('signer-ready');
    const [updates] = await signer.signTransactions([tx]);
    assert.ok(Object.keys(updates).length === 1 && updates[wallet] &&
      await sdk.verifySignature(publicKey, updates[wallet], tx.messageBytes), 'The ephemeral wallet did not produce exactly its own signature.');
    const signed = { ...tx, signatures: { ...tx.signatures, [wallet]: updates[wallet] } };
    const signedWire = sdk.getBase64EncodedWireTransaction(signed);
    const signature = sdk.getSignatureFromTransaction(signed);
    await onSigned?.({ action: expected.action, market: expected.market, signature, wallet, feeLamports: fee,
      blockhash: message.lifetimeToken, expiresAtBlockHeight, retireAfterBlockHeight });
    expected.signature = signature;
    expected.latestVerifiedSlot = latest.context.slot;
    expected.signedWire = signedWire;
    return signedWire;
  }

  async function authorize(expected, perform) {
    assert.ok(!pending, 'A signing action is already in progress.');
    pending = expected;
    try {
      const result = await perform();
      assert.ok(expected.signedWire && Boolean(expected.sent) === expected.maySend, 'The hosted action did not use its exact authorized submission mode.');
      if (expected.maySend) assert.equal(result, expected.signature, 'The hosted action returned a different transaction ID.');
      return result;
    } catch (error) {
      if (expected.expiredInvite && !expected.signedWire) throw expected.expiredInvite;
      throw error;
    } finally {
      pending = undefined;
    }
  }

  try {
    await context.exposeBinding('auraHostedRoleSign', sign);
    page = await context.newPage();
    await context.route('**/*', route => allowRoute(route, page, pending, onSendStatus));
    ({ hosted, runtime } = await navigate(page));
  } catch (error) {
    await context.close();
    throw error;
  }

  async function observe({ market, terms }) {
    const record = await readRecord(rpc, market);
    checkParticipants(record, caps);
    const independently = await sourceEvidence(rpc, record, terms);
    const actual = await runtime.evaluate(async ({ chain }, { market, terms }) =>
      chain.observeFinalizedBlock(await chain.read(market), terms), { market, terms });
    assert.deepEqual(actual, independently, 'The hosted observation disagrees with independent finalized devnet evidence.');
    return actual;
  }

  // Only this driver entry point gives the hosted methods the scoped one-shot binding.
  function invoke(method, input) {
    return runtime.evaluate(async ({ chain, market }, { method, input }) => {
      const sdk = globalThis.solanaWeb3;
      const sign = async (tx, key) => {
        const signed = await globalThis.auraHostedRoleSign(sdk.getBase64EncodedWireTransaction(tx), key);
        return sdk.getTransactionDecoder().decode(Uint8Array.from(atob(signed), char => char.charCodeAt(0)));
      };
      switch (method) {
        case 'approve': {
          const approval = await chain.approve(await chain.review(input.invite), input.quote, sign, true);
          return market.shareMarketInvite(location.href, input.invite, approval);
        }
        case 'fund': {
          const { invite, approval } = market.readMarketInvite(input.link);
          return chain.fund(await chain.review(invite), approval, sign, true);
        }
        case 'report': return chain.report(input.market, input.wallet, input.verdict, input.document, sign);
        case 'close': return chain.close(input.market, input.wallet, sign);
        default: throw new Error('Unsupported hosted signing action.');
      }
    }, { method, input });
  }

  return {
    async createOffer({ invitee, publishers, yesStake, noStake, minimumTransactions,
      acceptSlots = 750, observeSlots = 2250, reportSlots = 2250 }) {
      onOfferStage?.('validate-scope');
      requireRole('trader');
      assert.ok(Number.isSafeInteger(minimumTransactions) && minimumTransactions >= 0 && minimumTransactions <= 9_999_999_999,
        'Invalid block transaction threshold.');
      assert.ok([acceptSlots, observeSlots, reportSlots].every(value => Number.isSafeInteger(value) && value > 0) &&
        acceptSlots + observeSlots + reportSlots <= 30_000 && reportSlots > 64, 'Invalid bounded pilot deadline offsets.');
      yesStake = amount(yesStake);
      noStake = amount(noStake);
      checkParticipants({ yesWallet: wallet, noWallet: invitee, publishers, yesStake, noStake }, caps);
      const before = await rpc.getSlot({ commitment: 'confirmed' }).send(timeout());
      const terms = marketTerms(templates[0], '', String(minimumTransactions));
      onOfferStage?.('hosted-invite-and-quote');
      const { invite, quote } = await runtime.evaluate(async ({ chain, catalog }, input) => {
        const termsDocument = catalog.marketTerms(catalog.templates[0], '', String(input.minimumTransactions));
        const invite = await chain.makeInvite({ ...input, termsDocument });
        return { invite, quote: await chain.quote(await chain.review(invite)) };
      }, { yesWallet: wallet, noWallet: invitee, publishers, yesStake, noStake, minimumTransactions, acceptSlots, observeSlots, reportSlots });
      onOfferStage?.('verify-invite-and-quote');
      assert.ok(invite.termsDocument === terms && invite.yesWallet === wallet && invite.noWallet === invitee &&
        amount(invite.yesStake) === yesStake && amount(invite.noStake) === noStake, 'Hosted offer changed the requested participants, stakes, or terms.');
      assert.deepEqual(invite.publishers, publishers, 'Hosted offer changed the publisher order.');
      const market = await marketFromInvite(invite, caps);
      const after = await rpc.getSlot({ commitment: 'confirmed' }).send(timeout());
      const openedAt = market.acceptBy - BigInt(acceptSlots);
      assert.ok(openedAt >= before - 64n && openedAt <= after + 64n &&
        market.cutoff - market.acceptBy === BigInt(observeSlots) && market.reportBy - market.cutoff === BigInt(reportSlots),
      'Hosted offer changed the approved deadline scope.');
      const { fee, rent } = quoteAmounts(quote, caps, market.market);
      const expected = { action: 'approve', market: market.market, instruction: codec.fund(market, rent), payer: wallet,
        debit: yesStake + rent, quotedFee: fee, rent, validBefore: market.acceptBy, maySend: false };
      onOfferStage?.('hosted-approval');
      const { link, lifetime } = await authorize(expected, async () => {
        const link = await invoke('approve', { invite, quote });
        const decoded = confirmInvite(link);
        assert.deepEqual(decoded.invite, invite, 'The outgoing link changed the reviewed terms.');
        assert.equal(decoded.approval.transaction, expected.signedWire, 'The outgoing link changed the approved wire transaction.');
        assert.deepEqual(quoteAmounts(decoded.approval.quote, caps, market.market), { fee, rent },
          'The approved transaction quote changed the reviewed funding costs.');
        const lifetime = await verifyFundingApproval(decoded.approval, market, expected.instruction);
        return { link, lifetime };
      });
      return { market: market.market, invite: link, terms, acceptBy: invite.acceptBy, cutoff: invite.cutoff,
        reportBy: invite.reportBy, fee: quote.fee, rent: quote.rent, ...lifetime };
    },

    async accept(link, { requireExpiryDecline = false, dropFundingAcknowledgement = false } = {}) {
      requireRole('trader');
      assert.ok(typeof requireExpiryDecline === 'boolean' && typeof dropFundingAcknowledgement === 'boolean' &&
        !(requireExpiryDecline && dropFundingAcknowledgement), 'Select at most one funding test control.');
      const { invite, approval } = confirmInvite(link);
      const market = await marketFromInvite(invite, caps);
      assert.equal(market.noWallet, wallet, 'Only the named No wallet may accept this invite.');
      const { fee, rent } = quoteAmounts(approval.quote, caps, market.market);
      const instruction = codec.fund(market, rent);
      const inviteLifetime = await verifyFundingApproval(approval, market, instruction);
      const slot = await rpc.getSlot({ commitment: 'confirmed' }).send(timeout());
      assert.ok(slot < market.acceptBy && market.reportBy <= slot + 30_128n, 'The invite is outside the approved funding and deadline scope.');
      const height = await rpc.getBlockHeight({ commitment: 'confirmed', minContextSlot: slot }).send(timeout());
      if (height + 40n > inviteLifetime.expiresAtBlockHeight) throw new InviteBlockhashTooOld(inviteLifetime, height);
      assert.ok(!requireExpiryDecline, 'The expiry-only exercise did not reach the funding safety buffer.');
      const expected = { action: 'fund', market: market.market, payer: market.yesWallet,
        instruction, debit: market.noStake, quotedFee: fee, rent, validBefore: market.acceptBy,
        inviteLifetime, approval: approval.transaction, maySend: true, dropFundingAcknowledgement };
      try {
        await reviewInviteOnDesk(page, link, { ...market, termsDocument: invite.termsDocument });
        const signature = await authorize(expected, () => invoke('fund', { link }));
        return { market: market.market, signature, terms: invite.termsDocument };
      } catch (error) {
        if (!expected.used) {
          const validity = await rpc.isBlockhashValid(inviteLifetime.blockhash, {
            commitment: 'confirmed', minContextSlot: slot,
          }).send(timeout()).catch(() => null);
          if (validity?.value === false) throw new InviteBlockhashTooOld(inviteLifetime);
        }
        throw error;
      }
    },

    observe,

    async report({ market, terms }) {
      requireRole('publisher');
      const record = await readRecord(rpc, market);
      checkParticipants(record, caps);
      const slot = await rpc.getSlot(args).send(timeout());
      assert.ok(record.status === 'funded' && slot >= record.cutoff && slot < record.reportBy &&
        !record.reports.some(report => report.publisher === wallet), 'This publisher cannot report at the finalized slot.');
      const result = await observe({ market, terms });
      const instruction = codec.report(record, wallet, result.verdict, Buffer.from(result.evidenceSha256, 'hex'));
      const signature = await authorize({ action: 'report', market, payer: wallet, instruction, debit: 0n,
        validBefore: record.reportBy, maySend: true },
        () => invoke('report', { market, wallet, verdict: result.verdict, document: result.document }));
      return { signature, evidence: result.document, verdict: result.verdict, evidenceSha256: result.evidenceSha256 };
    },

    async close({ market }) {
      requireRole('relayer');
      const record = await readRecord(rpc, market);
      checkParticipants(record, caps);
      const slot = await rpc.getSlot(args).send(timeout());
      assert.ok(record.status === 'funded' && slot >= record.reportBy, 'Closing requires a funded market past its finalized reporting deadline.');
      const signature = await authorize({ action: 'close', market, payer: wallet, instruction: codec.close(record),
        debit: 0n, maySend: true }, () => invoke('close', { market, wallet }));
      return { signature };
    },

    async verify({ market, terms, evidence, allowMissing = false, reopen = false }) {
      assert.ok(!pending, 'Finish the in-progress signing action before verification.');
      if (reopen) {
        await runtime.dispose();
        ({ hosted, runtime } = await navigate(page));
      }
      const snapshot = await runtime.evaluate(async ({ chain, market: api }, input) => {
        const snapshot = await chain.exportRecord(input.market, { allowMissing: input.allowMissing });
        if (!snapshot) return null;
        return { ...snapshot, checks: await api.documentChecks(snapshot.record, input.terms, input.evidence) };
      }, { market, terms, evidence, allowMissing });
      if (!snapshot) return null;
      if (!reopen) return { ...snapshot, hosted };
      const { status, bundle } = await reopenProofOnDesk(page, snapshot, terms, evidence);
      return { ...snapshot, bundle, hosted: { ...hosted, status } };
    },

    async finish() {
      await context.close();
    },
  };
}
