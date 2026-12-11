# Signed sports results

The public free-picks board uses a separately locked, openly reusable fixture and result source. This document describes the independent signed-result prototype. [Upcoming picks](https://markets.foundraaura.com/markets/#picks)

## A result is a reusable statement about one event

The v1 test rule asks whether a named participant won a specified event. Before the event, the consumer commits to the exact contract bytes, including the event and ordered participant IDs, the selection, the evidence window, the source's identity and public key, and a specific edition and revision. A later receipt carries an Ed25519 signature over the source's event statement. The verifier obtains the expected contract SHA-256 independently, checks the original bytes, authenticates the signature, then passes the committed terms and observation to Lean. The source signs the event once. Different consumers can check the same fact against their own committed selections.

The Lean policy yields yes or no only for an exact binding and a final winner named in the original roster. A final draw, cancellation or abandonment without a claimed winner is void. Missing or postponed results stay pending. A contested result or a conflicting binding stays unresolved. An invalid signature is rejected before Lean receives an observation. A time window constrains the signed publication timestamp. The verifier does not infer a winner or treat the present time as evidence. There is no caller-supplied verdict or operator override.

```sh
lake build Foundra.AuraSportsOracle
AURA_TEST_SPORTS_LEAN=1 npm run test:aura-sports
node pilot/aura-sports-receipt.mjs COMMITTED_SHA256 CONTRACT.json RECEIPT.json
```

The CLI is a read-only prototype. Its proofs apply to the decision about the authenticated statement. Establishing that a key belongs to the league, that a single statement is canonical for the committed edition, and that the official source reported the real event correctly are separate requirements. A schedule record or a server re-signing an ordinary web response cannot stand in for an official signed result. The prototype has no production league signer, moves no funds, charges no fee, and does not call Aura's existing two-publisher devnet wager program.

## Reproduce the public demo

The public example is a fictional game between Harbor and Ridge. Its five receipts exercise the verifier on the same bytes as a simple reader that trusts a reported final winner. The comparison measures decisions on these examples. It makes no speed, cost, or industry accuracy claim.

With the repository's pinned Lean toolchain and Node 24 installed, run these commands from the project root on Linux or macOS.

```sh
npm ci
npm run verify:sports-demo
python3 -m http.server 8000 --bind 127.0.0.1 --directory build/public-oracle
```

Open `http://localhost:8000`. The page verifies the selected receipt signature in your browser and displays the corresponding Lean replay. The Solana report comes from running the certified receipt-anchor program in LiteSVM, an isolated Solana virtual machine. The anchor stores a commitment to the exact contract, signed result and verdict. The original writer attempts a second write and reads back the account bytes. This demonstrates the write-once property for that account. The source of the real-world result and the choice of which account to trust remain independent assumptions.

GitHub Actions also produces a `verified-sports-demo` artifact containing the standalone site, both machine-readable reports and the compiled Solana program. Each replay uses fresh local accounts. The evidence and anchor commitment stay the same across runs. The public demo only needs the contents of `build/public-oracle/` on a static HTTPS host.
