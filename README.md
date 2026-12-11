# Foundra Aura

**Take the other side.**

Aura is a peer-to-peer prediction app on **Solana devnet. Test SOL only.** Two named wallets agree to the exact terms, evidence rule, stakes and publisher roster before they fund a test wager.

[Open Aura devnet](https://markets.foundraaura.com/markets/) · [Verify the recorded settlement](https://markets.foundraaura.com/markets/?market=5QEvNBULfk5H7VeFCvUM5srkMzrp8qpWEuZRsE3GDUpj#verify) · [Settlement feed JSON](https://markets.foundraaura.com/api/aura-feed?market=5QEvNBULfk5H7VeFCvUM5srkMzrp8qpWEuZRsE3GDUpj)

- **No wallet needed:** browse the public board, try free headline picks or paper trading, and read finalized Aura records. Use **Verify a settlement** with an exact market address. If you have the original terms and evidence files, the verifier can compare their hashes with the on-chain commitments. The [Oracle Explorer](https://markets.foundraaura.com/oracle/) replays the published example against its source block and two matching reports.
- **Wallet required:** signing and funding an invite-only devnet wager, submitting a report as a named publisher, or closing a funded test market. Both peers sign the same funding transaction. Two matching publisher reports over the same evidence can settle a result; if no quorum forms by the reporting deadline, closing returns both stakes. Network fees and account rent are separate. Do not share private invite links: the exact terms are readable by anyone with the link.
- **Scope:** no mainnet funds, open public matching, or pooled/multiparty wagers. Finalized records prove what was committed and paid or refunded; publisher agreement alone does not prove external event truth. Browser and wallet compatibility vary.

See the [methodology](https://markets.foundraaura.com/methodology/), [machine-readable agent guide](https://markets.foundraaura.com/methodology/agent-guide.json), and [Oracle build instructions](AURA-BLOCK-ORACLE.md).

## Sports schedules and result verification

The sports board at `/sports/` lists up to 20 upcoming events per category, ordered by UTC start and then provider event ID. NCAA combines college football and men's and women's college basketball. MMA starts with the UFC feed. The board shows its observation time, limited coverage and feed outages. Draft result rules accept facts signed by the source identified in the original terms. [Sports oracle setup and verification](AURA-SPORTS-ORACLE.md)

## Run the desk

Use Node.js 24 or later. Install dependencies and run the local server.

```sh
git clone https://github.com/Foundra-Labs/Aura.git aura
cd aura
npm ci
npm run pilot:direct
```

Open [the local markets desk](http://localhost:3000/markets/). `npm run build:aura-static` builds the website assets in `build/direct-site/`. The Node server and the edge worker each supply the live API routes.

The [public wager board](https://markets.foundraaura.com/markets/#wagers) lists only finalized devnet accounts approved by both parties and included by the operator in `AURA_PUBLIC_WAGERS` (up to 20). It does not list invite links or party identities; the published verification example is independent of that list.

**Headline picks** are free browser practice, not on-chain records. Picks and custom challenges carry no funds; the link carries the challenge terms and selected side. The browser stores picks and checks deadlines on its own clock.

**Wallet test tools** offer rotating devnet challenges with a 64-slot observation window. The first finalized block in that window supplies the evidence. Drafting pauses when the slot sample is stale. A public challenge link carries a challenge ID, not a signed invite. [Challenge feed specification](pilot/aura-agent-guide.json)

Venue adapters are paused by default. Operators can set `AURA_ENABLED_VENUES` to a comma-separated list of `polymarket` and `kalshi` for uses covered by their data permissions. The Solana verifier, paper terminal, and custom drafts work without venue access.

**Official release examples** in the market desk replay the archived BLS December 2024 CPI release and the New York Fed’s SOFR record for January 2, 2025. Each example checks a pinned capture and validates the exact published field. The UI links to the original publisher and lets readers download the checked capture. Run `npm run test:official-sources` to repeat both checks offline. These examples are read-only. Future funded market rules need live capture, complete coverage and a committed edition policy. [BLS CPI release](https://www.bls.gov/news.release/archives/cpi_01152025.htm) · [New York Fed SOFR](https://www.newyorkfed.org/markets/reference-rates/sofr)

The [source and asset notices](THIRD-PARTY-NOTICES.txt) include the terms and disclaimers for the publisher captures. [New York Fed Terms of Use](https://www.newyorkfed.org/privacy/termsofuse)

### Capture and replay the November 2026 CPI pick

The practice pick closes at 13:25 UTC on December 10, 2026. Its evidence window runs from the scheduled BLS release at 13:30 UTC through 16:00 UTC. Capture the exact dated archive in a new directory during that window.

```sh
npm run capture:cpi-pick -- /tmp/aura-november-cpi-pick
npm run capture:cpi-pick -- --replay /tmp/aura-november-cpi-pick
```

The resulting `source.html` and `manifest.json` can be replayed at the CPI card under **What decides it?**. Replay checks the supplied byte digest, release identity and exact Table 1 cell. A suppressed reading stays unresolved. The manifest's observation time comes from the collector clock. Independent timestamp evidence is required to establish the publication vintage. [BLS release schedule](https://www.bls.gov/schedule/news_release/cpi.htm)

### Capture and replay the December 2026 Fed pick

The practice pick closes at 18:45 UTC on December 9, 2026. The capture window runs from 19:00 through 21:30 UTC. The exact December 9 FOMC statement resolves Yes when the upper target bound is below 4.00%, and No when the bound is 4.00% or higher.

```sh
npm run capture:fed-pick -- /tmp/aura-december-fed-pick
npm run capture:fed-pick -- --replay /tmp/aura-december-fed-pick
```

The Fed card can replay `source.html` and `manifest.json` under **What decides it?**. Replay checks the statement date, scheduled release time, canonical archive URL, original digest and exact target range. An unusable statement leaves the pick unresolved. The manifest records the collector's observation time. [FOMC calendar](https://www.federalreserve.gov/monetarypolicy/fomccalendars.htm)

### Capture an official edition

Run the collector against a specific publisher edition. For CPI, pass the reference month, release date, and exact USDL identifier. For SOFR, pass the effective date. Use a new output directory for each observation.

```sh
npm run capture:official-source -- bls-cpi 2024-12 2025-01-15 USDL-25-0021 /tmp/aura-cpi-capture
npm run capture:official-source -- nyfed-sofr 2025-01-02 /tmp/aura-sofr-capture
```

The collector saves the response body bytes returned by Fetch and a manifest with the source URL, exact edition, observation time, byte length, and SHA-256. The BLS manifest records the archive edition as observed. The NY Fed manifest preserves the publisher’s revision indicator. Capture a later edition into a new directory so each observation can be replayed independently. First-publication verification and correction coverage are separate checks before a captured source can settle a market.

Set `AURA_HELIUS_API_KEY` as a server-side secret to use Helius devnet for finalized `/api/aura-feed` reads. In Cloudflare, add it to the `foundra-aura-markets` Pages project’s production secrets. The service falls back to public devnet RPCs when Helius is unavailable. Wallet transactions continue through the browser’s devnet RPC.

## Connect Foundra LINK

The optional **Connect LINK** control on Markets opens Foundra LINK to approve an Aura-specific account identity. The Aura session lasts up to five minutes and can be ended with **Disconnect LINK**. Your wallet signs each Solana transaction.

In the production Aura Pages project, set the server-only secret `AURA_LINK_SESSION_KEY` to a new 32-byte random value encoded as base64url. For example, generate it with `node -p "require('node:crypto').randomBytes(32).toString('base64url')"`. Register `FOUNDRA_LINK_AURA_CALLBACK=https://markets.foundraaura.com/api/link/callback` on the LINK server. The Pages worker pins `https://foundralink.com` as the issuer and `https://markets.foundraaura.com` as the Aura origin. When the secret is unset, the Markets desk has its regular wallet flow.

For a local rehearsal, start LINK on `http://localhost:4173` with `FOUNDRA_LINK_AURA_CALLBACK=http://localhost:3000/api/link/callback`. Use a separate session key for the local Aura process.

```sh
AURA_LINK_ORIGIN=http://localhost:3000 \
AURA_LINK_ISSUER=http://localhost:4173 \
AURA_LINK_SESSION_KEY="$(node -p "require('node:crypto').randomBytes(32).toString('base64url')")" \
npm run pilot:direct
```

Open `http://localhost:3000/markets/` in a browser that supports Secure cookies on loopback. For a TLS proxy rehearsal, configure the two HTTPS origins explicitly on the Node processes and forward Aura's public `Host`. Run `npm run test:aura-link` for the authorization, token verification, session expiry, and disconnect checks.

## Verify the market code

Install Elan and run `npm ci` with Node.js 24. Run `npm run verify:aura-release` to build the certified program, compare its hash with the devnet deployment, and replay the finalized example. The replay reads Solana devnet without signing a transaction. [Proofs and verification commands](AURA-PROOF-MARKET.md)

Run `npm run check:aura-axioms` to check the recorded axiom dependencies of six release theorems. They cover quorum agreement, sealed market state, exact published odds, order fill prices, and admission roster invariants. The largest footprint among these theorems is `propext`, `Classical.choice`, and `Quot.sound`. [Lean axiom checks](AuraReleaseAxioms.lean)

To run the same settlement checks offline after installing dependencies, use `npm run verify:aura-market-example -- --replay`. The command checks the pinned SHA-256 of the captured devnet RPC observations and replays the accounts, transactions, and source block. Its result is conditional on the captured RPC responses. Run `npm run verify:aura-market-example` for fresh observations of the same market through Solana devnet. Both modes are read-only. [Captured observations](fixtures/aura-market-example-devnet.json)

## Contribute

Try the hosted devnet desk and report test results with a public market address or transaction signature. The admission and order-fill models cover work toward public wagers and multiparty markets. Contributors can fork this repository and propose changes through pull requests. [Beta feedback](mailto:info@foundralabs.com?subject=Foundra%20Aura%20beta%20feedback) · [Contribution guide](CONTRIBUTING.md) · [Security policy](SECURITY.md)

## License

Foundra Aura’s source code and documentation use the MIT License. The publisher captures retain their source terms, and Manrope is distributed under the SIL Open Font License. Trademark rights in the Foundra and Aura marks are reserved. [MIT License](LICENSE) · [Source and asset notices](THIRD-PARTY-NOTICES.txt) · [Manrope license](web/manrope-OFL.txt)
