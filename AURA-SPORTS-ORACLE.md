# Sports schedules and signed results

The sports board at `/sports/` lists the next 20 events the schedule provider reports in each category. The board refreshes daily. Start time in UTC determines rank, with the source event ID breaking ties. The board never fills a short category with invented events. NFL, NHL, NBA, WNBA, MLS, Formula 1 and MMA have one feed each. NCAA combines college football and men's and women's college basketball into one list. The MMA feed covers UFC. Formula 1 can include a qualifying session. A card, bout, session and race are distinct settlement subjects.

## Run a private development board

With Node 24, run these commands from the repository, then open `http://localhost:3000/sports/`.

```sh
npm ci
node pilot/aura-sports-board.mjs build/sports-schedule.json --development
npm run pilot:direct
```

TheSportsDB documents a one-record-per-league limit for the free development key. Missing times, unavailable feeds and conflicting records may further reduce coverage. Treat schedule entries as provider-reported listings. A source can mislabel a team or league. The page shows the snapshot time and marks an old snapshot as stale. The server accepts a development snapshot only on a loopback bind. Production serves normalized listings from its private cache. [Schedule API](https://www.thesportsdb.com/docs/api) and [data terms](https://api.thesportsdb.com/docs_terms_of_use.php).

## Daily collection

The Sports schedule workflow runs at 14:17 UTC daily and supports manual runs. Without a commercial schedule key it tests the development feed and logs category counts. The development records stay on the temporary runner. For public display, configure the appropriate provider plan and set the Actions secret `AURA_SPORTSDB_KEY`. Set repository variables `AURA_SPORTS_CF_ACCOUNT_ID` and `AURA_SPORTS_KV_NAMESPACE_ID`, and give the Actions secret `AURA_SPORTS_KV_API_TOKEN` write access to the designated KV account storage with appropriately limited credentials. Bind that namespace to the Pages project as `AURA_SPORTS_SCHEDULE`. The site reads the fixed key `sports-schedule-v1` at `GET /api/sports-schedule`. A total collection failure leaves the last saved snapshot intact. Production publication and website deployment are separate from merging the code.

## A result is a reusable statement about one event

The v1 test rule asks whether a named participant won a specified event. Before the event, the consumer commits to the exact contract bytes, including the event and ordered participant IDs, the selection, the evidence window, the source's identity and public key, and a specific edition and revision. A later receipt carries an Ed25519 signature over the source's event statement. The verifier obtains the expected contract SHA-256 independently, checks the original bytes, authenticates the signature, then passes the committed terms and observation to Lean. The source signs the event once. Different consumers can check the same fact against their own committed selections.

The Lean policy yields yes or no only for an exact binding and a final winner named in the original roster. A final draw, cancellation or abandonment without a claimed winner is void. Missing or postponed results stay pending. A contested result or a conflicting binding stays unresolved. An invalid signature is rejected before Lean receives an observation. A time window constrains the signed publication timestamp. The verifier does not infer a winner or treat the present time as evidence. There is no caller-supplied verdict or operator override.

```sh
lake build Foundra.AuraSportsOracle
AURA_TEST_SPORTS_LEAN=1 npm run test:aura-sports
node pilot/aura-sports-receipt.mjs COMMITTED_SHA256 CONTRACT.json RECEIPT.json
```

The CLI is a read-only prototype. Its proofs apply to the decision about the authenticated statement. Establishing that a key belongs to the league, that a single statement is canonical for the committed edition, and that the official source reported the real event correctly are separate requirements. A schedule record or a server re-signing an ordinary web response cannot stand in for an official signed result. The prototype has no production league signer, moves no funds, charges no fee, and does not call Aura's existing two-publisher devnet wager program.
