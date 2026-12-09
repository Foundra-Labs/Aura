import assert from 'node:assert/strict';
import { address, isAddress, isSignature, signature } from '@solana/kit';

const origin = 'https://faucet.foundralabs.com';
const grantLamports = 50_000_000;
let claimAttempted = false;

async function readBody(response, limit) {
  assert.ok(response.body, 'Foundra Faucet returned an empty response.');
  const reader = response.body.getReader();
  const chunks = [];
  let length = 0;
  try {
    while (true) {
      const { done, value } = await reader.read();
      if (done) break;
      length += value.byteLength;
      if (length > limit) break;
      chunks.push(value);
    }
  } catch {
    throw new Error('Foundra Faucet response could not be read.');
  } finally {
    await reader.cancel().catch(() => {});
    reader.releaseLock();
  }
  assert.ok(length <= limit, 'Foundra Faucet response exceeded its byte limit.');
  try {
    return new TextDecoder('utf-8', { fatal: true }).decode(Buffer.concat(chunks));
  } catch {
    throw new Error('Foundra Faucet response was not valid UTF-8.');
  }
}

function parseJson(text) {
  try {
    return JSON.parse(text);
  } catch {
    throw new Error('Foundra Faucet returned malformed JSON.');
  }
}

async function request(evidence, path, { method, type, statuses, body, limit, recipient }) {
  const url = `${origin}${path}`;
  await evidence.event('foundra-faucet-http-attempt', { method, url, ...(recipient ? { recipient } : {}) });
  let response;
  try {
    response = await fetch(url, {
      method,
      headers: {
        Accept: type,
        ...(body === undefined ? {} : { 'Content-Type': 'application/json', 'Content-Length': String(Buffer.byteLength(body)) }),
      },
      body,
      credentials: 'omit',
      redirect: 'manual',
      signal: AbortSignal.timeout(method === 'POST' ? 30_000 : 15_000),
    });
  } catch {
    await evidence.event('foundra-faucet-http-unavailable', { method, url });
    throw new Error('Foundra Faucet request failed.');
  }

  const browserVerificationRequired = response.headers.get('cf-mitigated') === 'challenge' ||
    response.headers.get('x-vercel-mitigated') === 'challenge';
  await evidence.event('foundra-faucet-http-response', {
    method, url, httpStatus: response.status, ...(browserVerificationRequired ? { browserVerificationRequired } : {}),
  });
  const contentType = response.headers.get('content-type')?.split(';', 1)[0].trim().toLowerCase();
  if (!statuses.includes(response.status) || contentType !== type || browserVerificationRequired || response.redirected) {
    await response.body?.cancel().catch(() => {});
    throw new Error('Foundra Faucet returned an unexpected status, content type, or verification challenge.');
  }
  return { httpStatus: response.status, text: await readBody(response, limit) };
}

export async function readFoundraFaucet(evidence) {
  const { text: page } = await request(evidence, '/', {
    method: 'GET', type: 'text/html', statuses: [200], limit: 96 * 1024,
  });
  assert.ok(page.includes("<h1 id='page-title'>Solana devnet faucet</h1>") &&
    page.includes("<p class='quantity'><strong>0.05 test SOL</strong> per successful claim</p>") &&
    page.includes("<button type='submit'>Request test SOL</button>") && page.includes('<code>/api/claims</code>'),
  'Foundra Faucet did not advertise the expected active native devnet SOL claim.');

  const { text } = await request(evidence, '/healthz', {
    method: 'GET', type: 'application/json', statuses: [200], limit: 8 * 1024,
  });
  const health = parseJson(text);
  assert.ok(health?.status === 'ready' && health.network === 'devnet' && health.asset === 'sol' &&
    typeof health.treasury === 'string' && isAddress(health.treasury) && health.treasury !== '11111111111111111111111111111111',
  'Foundra Faucet health did not identify a ready native Solana devnet treasury.');
  const treasury = address(health.treasury);
  assert.ok(page.includes(`href='https://explorer.solana.com/address/${treasury}?cluster=devnet'`),
    'Foundra Faucet desk and health disagree about the public devnet treasury.');
  return treasury;
}

export async function claimFoundraFaucet(evidence, recipient) {
  assert.ok(typeof recipient === 'string' && isAddress(recipient) && recipient !== '11111111111111111111111111111111',
    'Foundra Faucet requires a valid disposable recipient address.');
  assert.ok(!claimAttempted, 'Foundra Faucet claim was already attempted in this process.');
  claimAttempted = true;
  const { httpStatus, text } = await request(evidence, '/api/claims', {
    method: 'POST', type: 'application/json', statuses: [200, 202], body: JSON.stringify({ recipient }),
    limit: 8 * 1024, recipient,
  });
  const receipt = parseJson(text);
  const validStatus = httpStatus === 200 ? receipt?.status === 'finalized' :
    receipt?.status === 'submitted' || receipt?.status === 'pending';
  assert.ok(validStatus && receipt.network === 'devnet' && receipt.asset === 'sol' && receipt.lamports === grantLamports &&
    receipt.recipient === recipient && typeof receipt.signature === 'string' && isSignature(receipt.signature),
  'Foundra Faucet receipt did not match the authorized native devnet claim.');
  return signature(receipt.signature);
}
