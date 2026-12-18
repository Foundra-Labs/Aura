# Aura V6 research on score-based settlement

**Can a review pair pay No when A won 3–1?** In V5, yes. In the new local Solana program, both the finalization and each payment check the same three signed score records. If A wins 3–1 and the reviewers choose No, both stakes and reserves are refunded. The only question covered is whether A strictly outscores B. A tie also refunds.

- [Read the new findings and limitations](proof/score/README.md)
- [Inspect the Solana program](Foundra/AuraScoreMarket.lean), [score rule](Foundra/AuraScoreRule.lean) and [wire-level proofs](Foundra/AuraScoreWire.lean)
- [Review the 44 bank runs](proof/score/score.json) and [reproduction log](results/score-verification.log)

The proof requires at least one stored source record to be correct, absent or invalidated. This suffices to prevent an incorrect award. A single unresponsive source can force a refund. If all sources provide the same false score, the mechanism can pay the wrong side. The Lean counterexample is included. This research makes no claim that a signature establishes real-world truth or that every compiled instruction has been formally verified.

## Reproduce V6

From a clean extraction on Linux, use the official Lean 4.36.0 toolchain through Elan, Python 3.12, Git and Node 24.

```sh
sha256sum -c SHA256SUMS
python3 -B proof/score/reproduce.py --replay
npm ci --ignore-scripts
python3 -B proof/score/reproduce.py --experiment
```

The replay checks 25 named proofs and 4,108 declarations. The full run rebuilds the program and proof export, then repeats all 44 bank runs twice. V6 is a separate local research program. No real wagers, public endpoints, deployed programs or governance roles were changed.

---

The [earlier release](https://github.com/Foundra-Labs/Aura/releases/tag/aura-v5-settlement-research-v1) contains the V5 study below. Its programs, proof inputs and signed-result counterexample remain here for comparison.

# Aura V5 settlement research

**An empty wallet cannot veto the settlement decision. Reviewers can still agree on the wrong outcome.** Our signed-result control held the contract and result constant and observed opposite awards from V5. The separate reference check approved the correct award and required a refund for the contrary votes. V5 does not enforce this check on chain.

- [Read the dispute results, assumptions and counterexample](proof/independent/DISPUTES.md)
- [Read the original technical note](proof/independent/FINDINGS.md)
- [Inspect the constructive settlement proof](proof/independent/Resolution.lean), [truth assumptions](proof/independent/Truth.lean) and [reference policy](proof/independent/OracleRule.lean)
- [Inspect the signed comparison](proof/independent/signed.json), [review matrix](proof/independent/verdicts.json) and [rent measurements](proof/independent/paired.json)

## Reproduce the full study

Run from the archive root with the official Lean 4.36.0 toolchain, Git, Python 3.12 and Node 24. Use a fresh extraction for a cold build. Once Lean is installed the first two commands work offline. Installing npm dependencies requires a local cache or registry access.

```sh
sha256sum -c SHA256SUMS
python3 -B proof/independent/disputes.py --replay
npm ci --ignore-scripts
python3 -B proof/independent/disputes.py --experiment
```

The full export contains 97 named theorem bodies, including the original 31, and 9,554 checked declarations. Its uncompressed SHA-256 is `440319cc2754a6d3a42e388bfda46366f15ccf86fd110a0704708cc6a0e324cb`. The separate original commands below reproduce the narrower wallet study described in the four-page paper. The two programs are byte-identical across the studies.

## Original wallet study

**Local Solana prototype for new wagers.** A market can reach a final decision while both bettors have zero lamports. Each party can then be paid independently. V5 needs its own program address. The prototype leaves V3 and V4 wagers, governance and the public desk unchanged.

Read the [technical note](proof/independent/FINDINGS.md) for the matched experiment, funding tradeoff and proof statement. [All 40 records](proof/independent/paired.json) are machine-readable. Measurements are deterministic local boundary cases, not estimates of production failure rates.

## What the bettors agree to

At opening, each bettor locks the stake plus the minimum for a zero-data wallet. The reserve is refundable in every outcome, including a loss. Yes also covers any shortfall in the 952-byte market's rent deposit. That deposit stays in the permanent record along with any unsolicited excess. It is separate from the two refundable reserves. Transaction fees are separate too.

| Final decision | Yes receives | No receives |
| --- | --- | --- |
| Yes wins | Both stakes + Yes reserve | No reserve |
| No wins | Yes reserve | Both stakes + No reserve |
| Void, no proposal, unresolved dispute | Yes stake + Yes reserve | No stake + No reserve |

Amounts in the local LiteSVM experiment are in lamports. With stakes of 120,000 and 280,000, a 650,240 reserve per wallet and 5,486,400 record rent, the market starts with 7,186,880. Both wallets are emptied by signed transfers. Two reviewers agree on a verdict but submit different evidence hashes. At the review deadline the dispute becomes refundable. An independent payer can send the two payments in either order. Yes receives 770,240 and No receives 930,240. Only 5,486,400 remains. Always quote live rent at opening.

## Instructions and clients

Use `aura-independent-client.mjs`. The tests in `aura-independent.test.mjs` include complete signed funding, reports, challenges, reviews and settlement.

1. Prepare using `prepareAuraIndependentMarket` with the V4 evidence terms and `walletReserve` from `getMinimumBalanceForRentExemption(0)`. Pass the 952-byte quote to `fundAuraIndependentMarket`. Both sign the opening. The program verifies both amounts against the rent sysvar, with 1× and 2× thresholds supported. The `AUR5` address commits to the first 328 opening bytes and both wallets. The 336-byte instruction ends with the record rent deposit.
2. Reports, challenges and reviews follow V4. If publishers fail to agree, both stakes become refundable at `reportBy`. Unchallenged proposals can finalize from `challengeBy`. Disputed markets wait until `resolveBy`. A disputed outcome requires two matching signed reviews of the same verdict and digest. Otherwise both stakes are refundable.
3. Anyone can submit `finalizeAuraIndependentMarket(market)` with only the writable market. Opcode 3 records the result and slot once, leaving balances unchanged.
4. Submit `releaseAuraIndependentMarket(market, 'yes')` and `releaseAuraIndependentMarket(market, 'no')` in **separate transactions**. Opcode 6 takes the market, the selected original wallet and a side (0 or 1). The program rejects redirection and repeat payments. Separate submissions keep a failed transfer from rolling back the other payment or finalization.
5. Use `decodeAuraIndependentMarket` or `readAuraIndependentMarket`. The status describes the decision. For delivery read `released` and `due` for each side. The V5 record appends the wallet reserve and two payment markers at offsets 928, 936 and 944. Integers are little-endian u64.

A devnet keeper can poll one market after deployment. This command only reads state.

```sh
npm run keeper:aura-v5 -- --program "$PROGRAM" --market "$MARKET" --watch
```

For live fee spending the operator must explicitly add `--submit --keypair PATH --max-fee-lamports 5000`. Use a dedicated funded devnet payer. The example cap is per transaction. A run attempts each action at most once, checks the devnet genesis and program hash and uses finalized state to determine completion. An incomplete run can be restarted by any payer. One keeper has no authority over another.

## Reproduce the original 31-proof study

Run from the project root. We tested Linux x86-64, Python 3.12, Git, the official Lean 4.36.0 toolchain with Elan, Node 24.22.3 and npm 11.19.1. The standalone archive contains a source subset, the certified ELFs, the proof export, both Git dependency bundles and the Node lockfile. Use the commands below for that subset. The full repository has additional unrelated npm scripts.

```sh
# Standalone archive only. Verify the files and replay the exported terms offline.
sha256sum -c SHA256SUMS
python3 -B proof/independent/verify.py --replay

# Install the lockfile dependencies from npm or a populated cache.
npm ci --ignore-scripts

# Rebuild the proofs and programs, run 13 tests and repeat the 120 bank runs.
python3 -B proof/independent/verify.py --experiment
```

Start in a fresh extraction for a cold build. The verifier uses local bundles if present. In the full repository it can fetch missing dependencies at the pinned revisions. It builds the rent model with Aura's Lean toolchain. Use `--runtime PATH` for an existing clean checkout and `--output FILE` to save the uncompressed export. Without `--experiment` the source and proof checks require no npm dependencies. Add `--experiment` to check the pinned executables in `build/`, run 13 tests and regenerate the paired measurements. Both rebuilt ELFs and both packaged ELFs must match the same pinned hashes. In a source-only checkout use `npm run build:aura-challenge-market` and `npm run build:aura-independent-market` first to populate `build/`. The two negative controls alter temporary copies of the theorem statements. One adds a lamport to the credit. One drops the second debit from the balance identity. Lean must reject both.

To rerun just the experiment after installing dependencies, run `node proof/independent/paired.mjs > observed.json` and `cmp observed.json proof/independent/paired.json`. Output is canonical compact JSON with one trailing newline. The `balanceOrder` field defines each three-element array as Yes wallet, No wallet and record. Values exclude transaction fees paid by the separate payer. Each row holds the V4 start and end, V5 decision balances, two alternative first releases, and the common final result. The harness checks each repeat rejection against the latest record and balances. No RPC calls, wallet files or cluster connection are required.

## What the original study proves

The 31 selected proof terms use the `Foundra.AuraIndependentMarket` namespace. The verifier checks their presence, the Lean revision, the full export digest and the exact axiom set (`propext`, `Classical.choice` and `Quot.sound`). It then runs `leanchecker-paranoid` and `lean4lean`.

- `Payment.bothOrders` in `Sequence.lean` composes one decision with two independent empty-wallet releases. `Payment.Opening` holds initial assumptions at the deadline. For each next call, `Payment.Repack` specifies the same market key, data and balance and a valid, empty recipient. The proof derives success, exact credits, both markers, final escrow conservation and rent checks in either order. This is conditional on correct reserialization. It does not prove the bank implements it.
- `emptyRentIff` gives the exact threshold for a positive zero-data credit from zero. `reserveLowerBound` proves a necessary total of two wallet minima when each possible loser must recover its own positive reserve from zero. This is a lower bound for the specified payout policy.
- `Seal.oneAccount`, `Seal.refundFinalize` and `Seal.Sealed.noSecondFinalize` cover the one-account instruction, a live disputed market past both required deadlines without quorum, and finality of the decision.
- `conserved`, `paymentExact` and `Payment.fundedAtSeal` cover payout arithmetic and sufficiency of a fully funded record. `rentExact` and `rentQuoteMatches` relate the accepted opening amounts to the pinned rent model given the corresponding syscall values.
- `Payment.refundToEmpty` in `proof/independent/Bank.lean` starts at the wire entrypoint for the market and one empty zero-data recipient. Given the correct version, ownership, writable accounts, selected original key, fresh claim, arithmetic bounds and sufficient funding, the payment equals its stake plus reserve. Both account rent transitions pass for either rent mode. The opposite claim is preserved and remains funded. `Payment.releaseBound`, `Payment.Paid.noSecondRelease` and `Payment.Paid.independent` cover recipient binding, single use and payment independence.
- `belowMinimumRejected` captures the original failure for a positive payment below rent into a zero balance. `Payment.rentSafeRelease` also covers decisive results and return of the losing reserve.

These are source-level and modeled rent statements. They assume correct account serialization, funding and runtime inputs. Compiler certificates and execution tests provide separate evidence. There is no universal proof of V5 ELF equivalence, every bank transition, evidence truth or eventual transaction inclusion.

**Operating limits.** Solana needs a submitted transaction and a funded fee payer. No bettor or approved keeper is required after funding. Named publishers and reviewers still control their signed evidence. The rent guarantee requires the current record and recipient minimums to be covered. If rent rises, a payment can remain pending. In the rent-change test an underfunded release fails while the decision and the other release succeed. Nonstandard accounts can have additional constraints. No contract can force a validator to include a transaction.

## Pinned sources and licenses

| Component | Origin and revision | License |
| --- | --- | --- |
| Foundra Aura | Source files and both compiled programs in the archive | MIT, see LICENSE |
| LeanSVM compiler | [aeyakovenko/lean-svm](https://github.com/aeyakovenko/lean-svm/tree/b76768fa32c62ffe2e8287149e5814f7fe3cf041) at b76768fa32c62ffe2e8287149e5814f7fe3cf041 | Apache 2.0 |
| Solana rent model | [asymmetric-research/lean-svm](https://github.com/asymmetric-research/lean-svm/tree/61170a60b7ce155b2c95f95a896d9043fab707d6) at 61170a60b7ce155b2c95f95a896d9043fab707d6 | GNU AGPL v3 |
| Local test bank | [LiteSVM 1.6.3](https://www.npmjs.com/package/litesvm/v/1.6.3) | See package-lock.json and installed package notices |

The archive supplies the original two source repositories as Git bundles under proof/independent, including the original licenses and notices. Full upstream license texts are also under licenses/. The model is used for verification. It is separate from the deployed-program format. Node dependencies are resolved from the lockfile. The checksums in SHA256SUMS cover the archive contents. External checksums identify the whole ZIP, paper and machine-readable data.

| Object | SHA-256 |
| --- | --- |
| V4 ELF | 2c1762c6dca9fe862792a9acb48c26eff6e86936045293adfce8ddf4d169a238 |
| V5 ELF | 1a90c756c404378d0b2904884770197e776a91b1c5b28aac5470f948863a2260 |
| Uncompressed Lean export | 30832c8a0da922ed5aed246de8985862106d52a45dd3b1860505b45c1fbbf000 |
| Paired measurements | 2315021ffdf3a2023f06f3425e3110e211584c0c95d8e90fe9de16fed352a5f9 |
