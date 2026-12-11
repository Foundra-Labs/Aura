import * as sdk from '@solana/kit';
import { hashAuraDocument } from '../aura-proof-market-codec.mjs';
import { createDevnetRequest } from './direct-chain.js';
import { hex } from './direct-wire.js';
import { createMarketChain } from './aura-market-chain.js';
import { PROOF_MARKET_BINARY_SHA256, PROOF_MARKET_PROGRAM } from './aura-market-deployment.js';

export function createOfferVerifier({ request = createDevnetRequest(), now = Date.now } = {}) {
  return async (invite, approval) => {
    const chain = createMarketChain(PROOF_MARKET_PROGRAM, request, PROOF_MARKET_BINARY_SHA256, { now, sdk });
    const market = await chain.review(invite);
    const authorized = market.boardWager;
    const transaction = await chain.checkOffer(market, approval, { publicQuote: true });
    const approvalId = hex(await hashAuraDocument(sdk.getTransactionEncoder().encode(transaction)));
    return {
      eventId: authorized.event.id,
      eventTermsSha256: authorized.termsSha256,
      yesStake: String(market.yesStake),
      noStake: String(market.noStake),
      maker: market.yesWallet,
      approvalId,
      closesAt: authorized.event.closesAt,
    };
  };
}
