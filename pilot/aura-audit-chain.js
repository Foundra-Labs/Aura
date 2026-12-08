import { createAuraRecordCodec } from './aura-account-record-codec.mjs';
import { createDevnetRequest, DEVNET_GENESIS } from './direct-chain.js';
import { ANCHOR, requireValue } from './direct-wire.js';

export const AUDIT_PROGRAM = '99XEfbjoHPdiLUhMhpCjyYx1Q7UAU6GUyQK26FpC9ZSW';
const sdk = globalThis.solanaWeb3;
const codec = createAuraRecordCodec(sdk);
const config = { commitment: 'finalized', encoding: 'base64' };

export function createAuraAudit(request = createDevnetRequest()) {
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

  return {
    async audit(value) {
      const record = sdk.address(value);
      const { value: account } = await rpc('getAccountInfo', [record, config]);
      const challenge = await codec.readAuraAccount(AUDIT_PROGRAM, record, account);
      requireValue(challenge.terms.rule.anchorProgram === ANCHOR, 'The record uses a different Receipt Anchor deployment.');
      return challenge;
    },

    async receipts(challenge) {
      const sources = challenge.terms.rule.sources;
      const { value } = await rpc('getMultipleAccounts', [sources.map(source => source.receipt), config]);
      requireValue(value.length === sources.length, 'Devnet returned an incomplete receipt snapshot.');
      return Promise.all(value.map((account, i) => codec.checkAuraReceipt(challenge, i, account)));
    },
  };
}
