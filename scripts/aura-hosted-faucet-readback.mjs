import assert from 'node:assert/strict';
import { address, createSolanaRpc } from '@solana/kit';
import { auraDevnetGenesis } from '../pilot/aura-published-feed.mjs';

// Public recipient and lower bound from Actions run 48247327089. No signing keys exist for this readback.
const relayer = address('3pNL3gnzHqe27JMa3WEE786w57NQALSmst6JHb878fpY');
const preflightSlot = 531099693n;
const rpc = createSolanaRpc('https://api.devnet.solana.com');
const timeout = () => ({ abortSignal: AbortSignal.timeout(12_000) });

assert.equal(await rpc.getGenesisHash().send(timeout()), auraDevnetGenesis);
const finalizedSlot = await rpc.getSlot({ commitment: 'finalized', minContextSlot: preflightSlot }).send(timeout());
assert.ok(finalizedSlot >= preflightSlot);
const commitment = { commitment: 'finalized', minContextSlot: finalizedSlot };
const history = await rpc.getSignaturesForAddress(relayer, { ...commitment, limit: 10 }).send(timeout());
const balance = await rpc.getBalance(relayer, commitment).send(timeout());
assert.ok(balance.context.slot >= finalizedSlot);

console.log(JSON.stringify({
  format: 'foundra-aura/devnet-faucet-readback/v1',
  network: 'solana:devnet',
  pilotRun: '48247327089',
  relayer,
  finalizedSlot: balance.context.slot,
  finalizedBalanceLamports: balance.value,
  finalizedSignatures: history.map(({ signature, slot, err }) => ({ signature, slot, succeeded: err === null })),
}, (_, value) => typeof value === 'bigint' ? String(value) : value));
