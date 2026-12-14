# Foundra Aura

**Take the other side.**

Aura is a peer-to-peer prediction app on **Solana devnet. Test SOL only.** Two named wallets agree to the exact terms, evidence rule, stakes and publisher roster before they fund a test wager.

All stakes, rent, network fees, payouts and refunds use test SOL. Aura offers no real-money deposits, entry fees, prizes or cashouts. Test SOL cannot be redeemed through Aura.

[Open Aura devnet](https://markets.foundraaura.com/markets/) · [Verify the recorded settlement](https://markets.foundraaura.com/markets/?market=5QEvNBULfk5H7VeFCvUM5srkMzrp8qpWEuZRsE3GDUpj#verify) · [Settlement feed JSON](https://markets.foundraaura.com/api/aura-feed?market=5QEvNBULfk5H7VeFCvUM5srkMzrp8qpWEuZRsE3GDUpj)

- **No wallet needed:** browse the public board, try headline picks or paper trading, and read finalized Aura records. Use **Verify a settlement** with an exact market address. If you have the original terms and evidence files, the verifier can compare their hashes with the on-chain commitments. The [Oracle Explorer](https://markets.foundraaura.com/oracle/) replays the published example against its source block and two matching reports.
- **Wallet required:** signing and funding an invite-only devnet wager, submitting a report as a named publisher, or closing a funded test market. Both peers sign the same funding transaction. Two matching publisher reports over the same evidence can settle a result; if no quorum forms by the reporting deadline, closing returns both stakes. Network fees and account rent are separate. Do not share private invite links: the exact terms are readable by anyone with the link.
- **Scope:** no mainnet funds, open public matching, or pooled/multiparty wagers. Finalized records prove what was committed and paid or refunded; publisher agreement alone does not prove external event truth. Browser and wallet compatibility vary.

See the [methodology](https://markets.foundraaura.com/methodology/), [machine-readable agent guide](https://markets.foundraaura.com/methodology/agent-guide.json), and [Oracle build instructions](AURA-BLOCK-ORACLE.md).

## Long Tail submission: timestamped market context

**Built during the hackathon:** The [December 13 price-freshness update](https://github.com/Foundra-Labs/Aura/pull/42) separates CoinGecko's source update time from Aura's fetch time. The reference-price feed marks aging quotes stale and withholds quotes older than 15 minutes or without a valid source timestamp. This keeps an old SOL price from looking current when someone checks the dollar context for a test-SOL stake. The prices do not set odds or determine outcomes or payouts.

[Open the public reference-price panel](https://markets.foundraaura.com/markets/#reference-prices). No wallet needed. The screenshot is a point-in-time capture, not a live quote. [Data by CoinGecko API](https://www.coingecko.com/en/api).

![Aura's public reference price panel showing timestamped SOL, BTC, and ETH data with CoinGecko attribution](docs/screenshots/long-tail-reference-prices.jpg)

[Open the published settlement example](https://markets.foundraaura.com/markets/?market=5QEvNBULfk5H7VeFCvUM5srkMzrp8qpWEuZRsE3GDUpj#verify) and choose **Verify the devnet example**. The verifier shows the finalized Solana record, matching evidence and a 0.0004 test-SOL payout. This is a separate on-chain check, not a CoinGecko price settlement.

![Aura's signed-out devnet verifier showing a matched source replay, matching evidence, and the finalized test-SOL payout](docs/screenshots/long-tail-devnet-settlement.jpg)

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

**Headline picks** are browser practice, not on-chain records. Picks and custom challenges carry no funds; the link carries the challenge terms and selected side. The browser stores picks and checks deadlines on its own clock.

**Wallet test tools** offer rotating devnet challenges with a 64-slot observation window. The first finalized block in that window supplies the evidence. Drafting pauses when the slot sample is stale. A public challenge link carries a challenge ID, not a signed invite. [Challenge feed specification](pilot/aura-agent-guide.json)

**Draft a wager** from your own question and terms, or use the Solana block activity template. For a funded market, use the original terms and evidence files in the settlement verifier to check the recorded commitments.

**Official release example** in the market desk replays the archived BLS December 2024 CPI release. It checks a pinned capture and validates the exact published field. The UI links to the publisher and offers the capture as a download. [BLS CPI release](https://www.bls.gov/news.release/archives/cpi_01152025.htm)

**Demo predictions** let visitors make a practice pick and replay an archived result from NASA/JPL, NOAA, USGS, or the U.S. Treasury. Each card shows the original publisher, the decision rule, and the SHA-256 of the downloadable capture. The USGS capture and parser also feed an offline Lean replay. A prediction request creates an email draft for Foundra to review. It asks for the source, the locked edition or observation window, the Yes/No rule, and how to reproduce the evidence. [Replay demos](https://markets.foundraaura.com/markets/#replay-demos) · [Request a prediction](https://markets.foundraaura.com/markets/#request-prediction) · [USGS Lean replay](AURA-USGS-ARCHIVE.md)

**Shareable NOAA receipts** bundle the original response bytes, the decision rule, the verdict, and their fingerprints. The [receipt page](https://markets.foundraaura.com/receipts/) provides a copyable command and the JSON file. It starts with Hurricane Sandy, a historical example whose rule was pinned for replay after the event. For forward NOAA picks, compare the receipt's terms fingerprint with the one published before the pick closed. The computation is reproducible from the bundled bytes. Publisher authenticity and capture time depend on the source and collector.

With Node.js 24, the standalone verifier prints one JSON record on success and exits nonzero on verification failure. It runs offline from a downloaded receipt. It also accepts an HTTPS receipt URL with the `#sha256=` fingerprint from its share link. Use `--sha256 HASH` to pin a downloaded file's bytes and `--terms-sha256 HASH` to check a fingerprint you recorded independently before a pick closed.

```sh
node scripts/verify-noaa-receipt.mjs receipt.json
```

**Upcoming picks** use device-local selections. Each shared pick includes the fingerprint of the exact terms, including the named evidence URL, parser version, pick deadline and collection window. After the event, an hourly GitHub Actions collector can append the first usable response to the public `aura-event-evidence` branch. Missing, delayed or ambiguous records stay unresolved. The capture time comes from the collector clock. A digest checks the captured bytes, and the replay evaluates what those bytes report. [Upcoming picks](https://markets.foundraaura.com/markets/#picks) · [Archive branch](https://github.com/Foundra-Labs/Aura/tree/aura-event-evidence)

**Try a real event on devnet.** Choose **Test wager** on an upcoming pick. The ticket carries the locked source and exact event rule into an invite for two named wallets. Both bettors agree to three separate devnet reporter wallets, which can replay the same source. Get test SOL from the faucet for each wallet that signs a transaction. The ticket also links to the same event's practice pick, which needs no wallet. [Prediction board](https://markets.foundraaura.com/markets/#picks) · [Foundra Faucet](https://faucet.foundralabs.com/)

When a named reporting group is configured for an event, Aura can fill those three addresses in a blank ticket. Both bettors still review and agree to the wallets, and either can ask for different reporters before signing. The existing pick that needs no wallet remains available for every listed event. [Configure a devnet reporting group](AURA-PROOF-MARKET.md#list-a-devnet-reporting-group)

Share the funded market's settlement link with the publishers. They replay the same public archive and sign the derived verdict and archive hash. After the report slot, a wallet can close the market. Two matching reports pay the winner, and a missing quorum refunds both stakes. Solana enforces the signed slot deadlines and publisher agreement. The ticket estimates slots from the event's UTC schedule, and the browser checks the source and result separately.

**Live devnet odds.** A maker can choose to publish the exact stake split while signing an invite for a registered event. The board shows the most recent verified proposal for up to 45 seconds. Use the displayed stakes to start a new draft. Each invite names both wallets and locks its own test SOL stakes when funded. The server verifies the maker's signature and checks devnet availability before publishing the stake split. [Quote feed](https://markets.foundraaura.com/api/aura-offer-quotes)

For the hosted board, apply `pilot/aura-offer-quotes.sql` to a D1 database and bind it to the Pages production deployment as `AURA_OFFER_QUOTES`. The local desk uses in-memory SQLite for this feed. Its quotes reset when the server restarts.

The upcoming feed adds weather picks for the largest Census place in every state each day, worldwide USGS earthquake picks weekly, and daily NOAA Space weather picks. The city temperatures use specified airport stations and their pinned 1991–2020 monthly normals. Hawaii uses Urban Honolulu, a census-designated place. One bounded Aviation Weather Center request supports all 50 daily verdicts. It also lists the approved January 13 BLS CPI-U release. Published event IDs retain their terms after leaving the board. [Upcoming feed JSON](https://markets.foundraaura.com/api/aura-upcoming) · [NOAA Aviation Weather Center](https://aviationweather.gov/data/api/) · [NOAA climate normals](https://www.ncei.noaa.gov/products/land-based-station/us-climate-normals) · [Outcome and release policy](AURA-OUTCOME-RECONCILIATION.md)

Download the replay evidence from a resolved card and run `node scripts/replay-upcoming-evidence.mjs evidence.json` with Node 24 to reproduce its verdict. The three initial sources are the public-domain OpenFootball data for Liverpool–Leeds, the National Weather Service's exact PANC observation, and the U.S. Senate's official roll-call index. [Premier League schedule](https://www.premierleague.com/en/match/129070) · [OpenFootball data](https://github.com/openfootball/football.json) · [NWS observations](https://www.weather.gov/documentation/services-web-api) · [Senate roll-call index](https://www.senate.gov/legislative/LIS/roll_call_lists/vote_menu_119_2.xml)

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

## How CoinGecko API is used

The markets desk shows reference prices for SOL, Bitcoin, and Ethereum so visitors can see dollar context for the Solana asset behind test-SOL stakes. Aura’s server calls CoinGecko `GET /api/v3/coins/markets`. With `COINGECKO_API_KEY` unset, that is the public API on `https://api.coingecko.com`. When the variable is set, Aura tries the Pro API on `https://pro-api.coingecko.com` with the `x-cg-pro-api-key` header, and a 400 or 401 falls back to the Demo API on `https://api.coingecko.com` with `x-cg-demo-api-key`. Every request sends `User-Agent: foundra-aura/1.0`. The key stays on the server. The browser calls `/api/aura-reference-prices` and renders the returned USD price, 24-hour change, market-cap rank, market cap, and 24-hour volume.

The desk shows when Aura fetched the response (`observedAt`) separately from each asset’s CoinGecko update (`last_updated`, returned as `sourceUpdatedAt`). On each read, including cache hits, the server marks a quote `fresh` for less than one minute after its source update and `stale` from one through 15 minutes. The card shows that asset’s `sourceStatus`. Older quotes and quotes with missing, invalid or future update times are withheld. Other assets remain visible. The feed reports `stale` if any quote is stale or withheld and returns HTTP 503 with `unavailable` if no quote can be shown.

Aura reuses successful responses for one minute. After a rate limit or fetch failure it can reuse the previous response within the same 15-minute source limit. These reference figures never set odds or determine settlement. Every state includes a visible “Data provided by CoinGecko” link to [CoinGecko](https://www.coingecko.com/). Leave `COINGECKO_API_KEY` empty in [`.env.example`](.env.example) unless the deployment has a Pro or Demo key. The public API is enough for the desk, and it is subject to CoinGecko’s public rate limit.

## How Solana is used

Aura settles peer-to-peer test wagers on Solana devnet. Two named wallets sign one funding transaction that locks test SOL in a market account owned by the Aura proof-market program. Stakes, rent, network fees, payouts, and refunds are test SOL. Aura does not accept mainnet deposits, entry fees, or cash prizes, and test SOL cannot be redeemed through Aura.

The program stores the terms hash, evidence hash, publisher roster, and slot deadlines. Named publishers submit reports. Two matching reports can pay the winning side when a wallet closes the market after the report slot. If that quorum is missing, closing refunds both stakes. The hosted desk reads finalized accounts from public devnet RPC endpoints, or from Helius when `AURA_HELIUS_API_KEY` is set. Browser wallets sign on devnet. Settlement reads the Solana account state and the committed evidence. It does not read CoinGecko.

## Verify the market code

Install Elan and run `npm ci` with Node.js 24. Run `npm run verify:aura-release` to build the certified program, compare its hash with the devnet deployment, and replay the finalized example. The replay reads Solana devnet without signing a transaction. [Proofs and verification commands](AURA-PROOF-MARKET.md)

Run `npm run check:aura-axioms` to check the recorded axiom dependencies of eight release theorems. They cover executable quorum selection, report deadlines, sealed market state, exact published odds, order fill prices, and admission roster invariants. The largest footprint among these theorems is `propext`, `Classical.choice`, and `Quot.sound`. [Lean axiom checks](AuraReleaseAxioms.lean)

To run the same settlement checks offline after installing dependencies, use `npm run verify:aura-market-example -- --replay`. The command checks the pinned SHA-256 of the captured devnet RPC observations and replays the accounts, transactions, and source block. Its result is conditional on the captured RPC responses. Run `npm run verify:aura-market-example` for fresh observations of the same market through Solana devnet. Both modes are read-only. [Captured observations](fixtures/aura-market-example-devnet.json)

## Contribute

Try the hosted devnet desk and report test results with a public market address or transaction signature. The admission and order-fill models cover work toward public wagers and multiparty markets. Contributors can fork this repository and propose changes through pull requests. [Beta feedback](mailto:info@foundralabs.com?subject=Foundra%20Aura%20beta%20feedback) · [Contribution guide](CONTRIBUTING.md) · [Security policy](SECURITY.md)

## License

Foundra Aura’s source code and documentation use the MIT License. The publisher captures retain their source terms, and Manrope is distributed under the SIL Open Font License. Trademark rights in the Foundra and Aura marks are reserved. [MIT License](LICENSE) · [Source and asset notices](THIRD-PARTY-NOTICES.txt) · [Manrope license](web/manrope-OFL.txt)
