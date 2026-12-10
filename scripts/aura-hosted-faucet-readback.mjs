import assert from 'node:assert/strict';
import { address } from '@solana/kit';
import { auraDevnetGenesis } from '../pilot/aura-published-feed.mjs';
import { createPacedDevnetRpc } from './aura-hosted-devnet-rpc.mjs';

const [argument, ...extra] = process.argv.slice(2);
assert.ok(extra.length === 0 && [undefined, '--funded-expiry', '--ack-airdrop'].includes(argument));
const fundedExpiry = argument === '--funded-expiry';
const acknowledgementAirdrop = argument === '--ack-airdrop';
// Public recipient addresses from the recorded Actions runs.
const recipients = {
  ack: { key: '7KvYTeNnWS3BRnD2BswwXHTWdcBtPPMBYQwzm4bZ69qD', run: '48470137804', slot: 531419139n },
  expiry: { key: '7YMWRbNsHjAfSRcu4zKp9PE1nGHdWTzSWvgqD6eUpn8H', run: '48455837251', slot: 531391369n },
  original: { key: '3pNL3gnzHqe27JMa3WEE786w57NQALSmst6JHb878fpY', run: '48247327089', slot: 531099693n },
};
const recipient = acknowledgementAirdrop ? recipients.ack : fundedExpiry ? recipients.expiry : recipients.original;
const relayer = address(recipient.key);
const preflightSlot = recipient.slot;
const rpc = createPacedDevnetRpc();
const timeout = () => ({ abortSignal: AbortSignal.timeout(12_000) });

assert.equal(await rpc.getGenesisHash().send(timeout()), auraDevnetGenesis);
const finalizedSlot = await rpc.getSlot({ commitment: 'finalized', minContextSlot: preflightSlot }).send(timeout());
assert.ok(finalizedSlot >= preflightSlot);
const commitment = { commitment: 'finalized', minContextSlot: finalizedSlot };
async function readWallet(wallet) {
  const history = await rpc.getSignaturesForAddress(wallet, { ...commitment, limit: 10 }).send(timeout());
  const balance = await rpc.getBalance(wallet, commitment).send(timeout());
  assert.ok(balance.context.slot >= finalizedSlot);
  return { address: wallet, finalizedSlot: balance.context.slot, finalizedBalanceLamports: balance.value,
    finalizedSignatures: history.map(({ signature, slot, err }) => ({ signature, slot, succeeded: err === null })) };
}

const pilot = await readWallet(relayer);
let evidence;
if (fundedExpiry) {
  const donor = await readWallet(address('8FLKyH4c5txQoct2b7Mg6P22t1rVgWgcNzPeG2ESEcuJ'));
  const treasury = address('8BkekujdKVWiiBahHFgkKgHbJws22CHur7KQogEcbtBA');
  const treasuryBalance = await rpc.getBalance(treasury, commitment).send(timeout());
  assert.ok(treasuryBalance.context.slot >= finalizedSlot);
  evidence = { format: 'foundra-aura/devnet-expiry-faucet-readback/v1', network: 'solana:devnet', pilotRun: recipient.run,
    finalizedSlot, donor, relayer: pilot, treasury: { address: treasury, finalizedBalanceLamports: treasuryBalance.value } };
} else if (acknowledgementAirdrop) {
  evidence = { format: 'foundra-aura/devnet-ack-airdrop-readback/v1', network: 'solana:devnet', pilotRun: recipient.run,
    finalizedSlot, relayer: pilot };
} else {
  const { address: _, ...observations } = pilot;
  evidence = { format: 'foundra-aura/devnet-faucet-readback/v1', network: 'solana:devnet', pilotRun: recipient.run,
    relayer, ...observations };
}
console.log(JSON.stringify(evidence, (_, value) => typeof value === 'bigint' ? String(value) : value));
