# Aura proof markets

Aura supports peer-to-peer predictions on Solana devnet. Two named wallets take opposite sides and agree on the terms and evidence rule before funding with test SOL. At funding, both sign the exact terms digest, stakes, three slot deadlines, and roster of three distinct publisher keys. The market address commits to those fields, the wallet addresses, and a nonce. Each publisher key can authorize one report with a Yes, No, or Void verdict and the SHA-256 digest of its evidence. The parties choose the publishers and assess who controls the keys.

After the reporting window closes, any relayer can submit the closing transaction. Two reports must agree on both the verdict and the evidence digest. Yes or No pays both stakes to the matching wallet. A Void quorum returns both original stakes. If no two reports agree, both wallets also get their stakes back. There is no closing fee charged by the program. The separate Solana transaction fee is paid by the relayer.

## Check a close without a wallet

Build the desk with `npm ci` and `npm run build:aura-static`. From the same checkout, run:

```sh
npm run keeper:aura -- --market "$MARKET" --quote-fee-payer "$PAYER_PUBLIC_ADDRESS"
```

The keeper reads Solana devnet directly. For a market ready to close, the JSON shows each wallet’s expected payout, the quoted transaction fee and its payer, the public keys required to sign, the current rent-exempt minimum, and the balance expected to remain in escrow after payout. Any excess balance is included in the retained amount. Open the quote with public addresses only. The command signs and submits nothing. A quote describes the observed state. Successful receipt by both wallets requires an executed close.

## Terms both sides can review

Publish the exact terms document and give each wallet the same bytes before signing. Include the question, source and observation window, snapshot or version used, which corrections count, the deadline, and what missing or disputed evidence means. For example, a Bitcoin movement market could reference an explicit wallet list and a required confirmation count fixed at funding. The author can issue a new offer with revised terms and a new market address.

The account records the terms hash and each authorized report’s verdict, slot, and evidence hash. The publisher signatures are in the report transactions. The program compares report hashes. Publishers must distribute the matching evidence bytes if someone else is to audit the result. A quorum attests to publisher agreement. Independently checking an external event requires the agreed source and its evidence.

The web invite’s URL fragment carries the exact terms and the Yes wallet’s approval. Anyone with the link can read those terms. For byte-level workflows, the Node client accepts salted terms from `preparePrivateTerms` in the [invitation client](head-to-head-client.mjs). Distribute those bytes through a private channel with the invitee and publishers. The wallet addresses, stakes, publisher keys, and settlement are public on Solana.

## Build and verify

```sh
npm ci
npm run build:aura-proof-market
npm run check:aura-binary
npm run test:aura-proof-market
npm run test:aura-market-desk
npm run test:aura-rehearsal
npm run build:aura-match
npm run build:aura-order-fill
npm run test:aura-match
npm run test:aura-feeds
npm run verify:aura-market-example
```

Use [the client](aura-proof-market-client.mjs) to prepare an offer, build the two-wallet funding instruction, submit a publisher report, and close the market. Both wallets can derive the same address from the offer fields and nonce. A finalized account read provides the terms commitment and report entries. The client compares the resulting quorum and deadline to the recorded status and calculates the expected payout from the stake amounts. Checking balance movements and transaction signatures requires the transaction history.

| Check | What it establishes |
| --- | --- |
| [Lean source](Foundra/AuraProofMarket.lean) | Two quorums over the same three reports cannot disagree on the report value. The pair check compares the full verdict and digest. Missing signatures, duplicate reports, and late reports fail at the specified guards. With the expected ownership and schema, the report and close handlers leave a sealed account unchanged. |
| [Compiled program in LiteSVM](aura-proof-market-smoke.mjs) | Signed funding, reporting, both payout paths, and both refund paths. Matching verdicts over different digests yield a no-quorum refund. Wrong publishers and altered terms are rejected. |
| [Market desk in LiteSVM](pilot/aura-market-desk-smoke.mjs) | Wallet Standard approval and funding, rejection of expired approvals before wallet signing, regeneration of an invite for the same market, and document checks. X API behavior is tested with mocked responses. |
| [Rehearsal model](Foundra/AuraRehearsal.lean) | The Lean kernel checks exact fill capacity, the cost bound, debit conservation, winning credit, and an exact refund when quorum is absent. The test compares the browser order book with 660 Lean-generated quote vectors and exercises both winning outcomes and no-quorum refunds. |
| [Bilateral matcher](Foundra/AuraMatch.lean) | The Lean kernel checks that a quote exists exactly when both positive caps can cover the pot. Every quote conserves the pot and respects both caps. LiteSVM compares the certified sBPF instruction with the browser quote on small cases and at the u64 boundary. |
| [Exact order fill](Foundra/AuraOrderFill.lean) | The model proves a fill honors both prices, respects available shares, and fully funds the payout. The certified quote checks exact prices, positive quantity, and the u64 collateral limit. |
| [Read-only devnet replay](verify-aura-market-example.mjs) | The archived opening, reports, and closing transaction match the committed terms and named signers. The deployed program hash, wallet balance changes, and reconstructed evidence bytes match the example. This check depends on a devnet RPC with the historical account, transactions, and block. |

Use `npm run verify:aura-release` to rebuild with LeanSVM certification, compare the resulting ELF to the pinned deployment hash, and independently verify the executable bytes and example through finalized devnet RPC. CI runs the build and local hash check without an RPC dependency. The JSON from `npm run --silent check:aura-binary` records the compiler revision, entry point, and verified executable hash.

The compiler's checks cover the lowering gate, validated optimization, and program refinement within LeanSVM's stated model. The live example checks one deployed program and recorded settlement. A program upgrade needs a separately reviewed deployment pin and behavior checks for the affected invariants. [LeanSVM compiler guarantees](https://github.com/aeyakovenko/lean-svm/blob/b76768fa32c62ffe2e8287149e5814f7fe3cf041/README.md)

## Trade rehearsal and devnet following

Run `npm run pilot:direct` and open `/markets/`. The paper book fills whole shares from the best available prices. Each share pays 1,000 paper lamports if its side wins. Running settlement closes the book, derives the simulated observation, and checks for two distinct publishers with the same verdict and evidence digest. A missing quorum credits each order's exact entry cost. Paper balances and positions are session-local. The browser executes JavaScript, with the Lean model and generated vectors checking its calculation rules during development.

For a funded devnet market, enter its address in **Verify a settlement** and choose **Follow market**. The browser verifies the pinned program and reads finalized records every 15 seconds while following. It stops at a verified settlement. Reports, funding, and closing on devnet use the wallet-signed actions in the desk. The pinned Lean toolchain and LeanSVM revision are in `lean-toolchain` and `lake-manifest.json`.

For a new Solana block activity wager, load the exact terms and select **Read finalized block evidence** after the 64-slot window finalizes. The verifier reads the first finalized block, checks that its parent precedes the window, and derives the verdict from its transaction count. The evidence commits to the ordered signature list by SHA-256. Each publisher can generate the same evidence independently before signing.

## Create a wager and verify its terms

Draft from your own text or use the Solana block activity template. Name the question, identify the evidence source and observation window, and state how the evidence maps to Yes, No, or Void. Enter the stakes for both wallets. Both parties review the odds and sign the same funding transaction.

[AuraMoneyline.lean](Foundra/AuraMoneyline.lean) proves that a valid split preserves the pot and gives both sides a positive stake. It also proves that the Yes stake computed from a basis-point quote rounds to the nearest lamport, with half ties rounded up. `npm run test:aura-moneyline` compares the browser calculation against Lean for every basis-point price at ten pot sizes, including the u64 boundary.

The draft ticket shows the winner’s gross payout and each side’s profit before funding costs. The signing review shows each wallet’s exact debit, including the fee and rent deposit paid by Yes. A signed invite remains reviewable after the blockhash expires. Once funded, **Follow settlement** opens the verifier with the original terms and waits for a finalized account.

To replay an existing signed offer, review the original invite. After funding, enter the market address and upload the original **Exact terms file** and **Exact evidence file** in the verifier. The browser hashes the file bytes and compares them with the finalized account commitments. A saved proof bundle includes those documents for replay.

| GET endpoint | Output |
| --- | --- |
| /api/aura-feed | The published devnet example. Live snapshots check the finalized account and match the bundled terms and evidence bytes to its commitments. The response links the proof package. |
| `/api/aura-feed?market=<address>` | Check the pinned program and finalized Aura v3 account for this address, read the terms and evidence commitments, and reconstruct the payout from the recorded stakes and quorum. A refund without quorum carries a null outcome and evidence hash. |

Aura address lookups report `fresh` when the finalized account is read successfully. Error responses include 400 `invalid_market` for an invalid query, 404 `not_found` for an address without an Aura account, 409 `pending` while the market awaits settlement, and 503 `unavailable` when the record cannot be checked.

The unfiltered example route can return a cached `stale` snapshot. The hosted Pages archive can serve the bundled example when live verification fails, including for an address lookup of that exact market. That response has `status: archived` and gives the release verification time in `observedAt`. Use `npm run verify:aura-market-example` with historical devnet RPC to reproduce the example's finalized transactions, balance changes, and original block evidence.

## List a devnet reporting group

Aura Pages reads `AURA_DEVNET_REPORTER_ROSTER` as public JSON. Set `format` to `foundra-aura/devnet-reporter-roster/v1`, `network` to `solana:devnet`, and `program` to the pinned address in `pilot/aura-market-deployment.js`. Supply the group's public `label`, three distinct devnet public addresses in the `reporters` array, the exact covered registry IDs in `eventIds`, and an ISO UTC `expiresAt` including milliseconds. The local direct server accepts the same environment variable. The listing returns public fields only. An absent, expired, malformed or out-of-scope configuration supplies no defaults.

Before listing a group, verify that all three operators control their named wallets and agree to report during the covered events' windows. Rehearse one funded test wager with two separately run replays of the exact archive and confirm the matching evidence hash and finalized payout. Check `GET /api/aura-devnet-reporters?event=EVENT_ID` for the covered event. The listing adds convenience at draft time. Operators still submit their reports separately, and the program accepts two matching reports from the three wallets. Listing expiry stops new prefills while already signed terms retain their chosen wallets.

The December 13 Anchorage devnet pilot uses a separate private Worker. After the NOAA collection window opens, it replays the full archived response for the exact event and selects one finalized, funded market with the canonical terms and configured reporter roster. Missing evidence or multiple matching markets block automatic signing. The Worker records the selected account and signed transaction lifetimes in SQLite before submission. It signs with the first two Foundra-operated reporters and closes only after both reports finalize and the reporting slot passes. A verified receipt checks the close instruction, the pot credited to the winning wallet, retained escrow rent and the separate fee. The source archive still depends on the original NOAA observation and Foundra's collection. [Discovery and selection](pilot/aura-anchorage-discovery.mjs) · [Reporting and verification](pilot/aura-anchorage-runner.mjs)

After compiling the pinned v3 program, run `npm run test:aura-anchorage-worker` and `npm run build:aura-anchorage-worker`. The bundle expects a SQLite Durable Object binding named `AURA_ANCHORAGE_RUN` and the private custody bindings. Use `AnchorageSettlement` for the class. The job accepts public devnet RPC responses and the exact Anchorage evidence route. The Worker returns 404 to HTTP requests. Cron invocations stop taking actions at midnight UTC on December 17. The fee quote for each of three actions is capped at 5,000 test lamports. Each action can retry once after the previous signature is absent and its finalized expiry height has passed.

## Match a wager and run the keeper

In a custom draft, expand **Match stake limits** to quote an exact split for a target payout under both entered stake caps. Review the proposed odds and both stakes before signing. The certified quote instruction runs independently in LiteSVM. Devnet funding uses the pinned v3 two-wallet program.

After building the static assets, inspect one finalized market and its permitted next action.

    npm run build:aura-static
    npm run keeper:aura -- --market MARKET_ADDRESS

The keeper is read-only by default. With --watch it polls every 15 seconds until the market has settled or its reporting window has ended. An operator can opt in to one closing submission with --submit, a dedicated devnet --keypair, and --max-fee-lamports. The keeper verifies the pinned binary and the transaction fee before signing. It uses the on-chain quorum and deadline for the payout or refund. The market-desk tests exercise the keeper signature path in LiteSVM.

## Wager access and participation

The live v3 desk funds an invite-only, two-party wager. The admission model covers the other combinations for a future escrow program. It proves that a wallet can join only while eligible, before the deadline, with a seat available. A successful join preserves unique wallets and respects the configured capacity. Transaction signature verification is a precondition of the model. [Lean admission model](Foundra/AuraAdmission.lean)

| Mode | Admission and funding |
| --- | --- |
| Invite-only, two-party | The named counterparty signs the same transaction as the maker. This mode is available on devnet. |
| Public, two-party | A maker escrows a stake for one open seat. The first eligible wallet to sign and fund the exact counter-stake fills it. Unfilled funds can be reclaimed after expiration. |
| Invite-only, multiparty | Wallets on a committed allowlist join up to the market capacity. Eligible wallets can match multiple fixed-price positions. |
| Public, multiparty | Any eligible signer can join until the market fills or its joining window ends. Each matched position keeps the price its signers accepted. |

For an on-chain order book, signed orders should commit to the program, market, side, quote ticks, quantity, expiry, and nonce. The fill model checks that complementary prices fully fund the payout per share, and proves that a match honors both submitted prices and fits the available shares. The program still needs to enforce price and sequence priority, track remaining signed quantity, and release unfilled collateral on expiry or cancellation. Aura can publish its own best bid, best ask, and last fill. External outcomes still need the agreed evidence mechanism. [Lean order fill model](Foundra/AuraOrderFill.lean)

The certified quote instruction takes five u64 little-endian words and zero accounts. Supply payout per share, Yes remaining shares, Yes lamports per share, No remaining shares, and No lamports per share. It returns three u64 words containing fill shares, Yes stake, and No stake. The caller binds those inputs to the two order approvals and enforces escrow and remaining quantity.

## Account layout

The market uses a 432-byte program-derived account. The program checks the exact rent-exempt deposit against the Rent sysvar before taking either stake. The deposit stays with the account to keep the audit record available. The client derives a canonical `AUR3` PDA with bump 255 from the opening instruction bytes (excluding rent) and the two wallet addresses.

| Offset | Field |
| ---: | --- |
| 0 | Status, deadlines, stakes, and closing slot |
| 56 | Yes and No wallet addresses |
| 120 | Terms SHA-256 digest |
| 152 | Challenge nonce |
| 184 | Three publisher addresses |
| 280 | Schema version |
| 288 | Three 48-byte reports containing verdict, slot, and evidence digest |

The v3 program has a devnet deployment for the recorded example. The v2 deployment has its own program ID, account format, and browser flow. A fresh v3 program deployment or a changed binary requires updating the pinned program identity in the verifier.
