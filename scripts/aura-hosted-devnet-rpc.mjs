import { setTimeout as sleep } from 'node:timers/promises';
import {
  createDefaultRpcTransport,
  createSolanaRpcFromTransport,
  isSolanaError,
  SOLANA_ERROR__RPC__TRANSPORT_HTTP_ERROR,
} from '@solana/kit';

const endpoint = 'https://api.devnet.solana.com';
const minStartIntervalMs = 600;
const defaultCooldownMs = 2_000;
const maxTimerDelayMs = 2_147_483_647;
let tail = Promise.resolve();
let earliestStart = 0;
let cooldownEnds = 0;

export function noteDevnetRateLimit(retryAfter) {
  const value = typeof retryAfter === 'string' ? retryAfter.trim() : '';
  let delay = NaN;
  if (/^\d+$/.test(value)) delay = Number(value) * 1_000;
  else if (/^(?:Mon|Tue|Wed|Thu|Fri|Sat|Sun)/i.test(value)) delay = Date.parse(value) - Date.now();
  const cooldown = Number.isFinite(delay) ? Math.max(delay, 0) : defaultCooldownMs;
  cooldownEnds = Math.max(cooldownEnds, performance.now() + cooldown);
}

async function runWhenReady(work, signal) {
  while (true) {
    signal?.throwIfAborted();
    const now = performance.now();
    const remaining = Math.max(earliestStart, cooldownEnds) - now;
    if (remaining <= 0) {
      earliestStart = now + minStartIntervalMs;
      return work();
    }
    await sleep(Math.min(Math.ceil(remaining), maxTimerDelayMs), undefined, { signal });
  }
}

export async function withPacedDevnetRequest(work, signal) {
  signal?.throwIfAborted();
  const queued = tail.then(() => runWhenReady(work, signal));
  // Give each caller its own result while holding the queue until its work settles.
  tail = queued.then(() => {}, () => {});
  if (!signal) return queued;

  const { promise: canceled, reject } = Promise.withResolvers();
  const onAbort = () => reject(signal.reason);
  signal.addEventListener('abort', onAbort, { once: true });
  try {
    return await Promise.race([queued, canceled]);
  } finally {
    signal.removeEventListener('abort', onAbort);
  }
}

export function createPacedDevnetRpc() {
  const transport = createDefaultRpcTransport({ url: endpoint });
  return createSolanaRpcFromTransport(request => withPacedDevnetRequest(async () => {
    try {
      return await transport(request);
    } catch (error) {
      if (isSolanaError(error, SOLANA_ERROR__RPC__TRANSPORT_HTTP_ERROR) && error.context.statusCode === 429) {
        noteDevnetRateLimit(error.context.headers?.get('retry-after'));
      }
      throw error;
    }
  }, request.signal));
}
