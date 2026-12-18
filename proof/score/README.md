# Can reviewers award the wrong side of a 3–1 game?

**A V5 review pair could. This V6 prototype requires matching signed final scores before it can pay either side.** The prediction is strictly “Will A finish with more points than B?” A tie refunds both. The rule covers exactly this question and its agreed match, participant order and scoring convention. It does not interpret arbitrary predictions.

| Same synthetic final score of 3–1 | Decision | Yes receives | No receives |
| --- | --- | ---: | ---: |
| Unchallenged Yes proposal with correct evidence | Yes | 1,050,240 | 650,240 |
| Challenged Yes proposal upheld with correct evidence | Yes | 1,050,240 | 650,240 |
| Reviewers choose No using the very same evidence | Refund | 770,240 | 930,240 |
| A missing source, a different score or the wrong evidence digest | Refund | 770,240 | 930,240 |

For the paired review test, we compared every byte of the 1,120-byte market immediately before finalization. Only the two 64-bit review verdicts differed. The terms, source scores, proposal, challenge, vote times and all evidence digests were identical. The test checks this equality in both payment orders. The `fixedScore` entry in the results records the hash after zeroing the two verdict words at offsets 832 and 880.

Credits in lamports include each party's 650,240 reserve. The stakes are 120,000 Yes and 280,000 No. Both wallets were emptied before finalization. An independent payer signed and paid transaction fees. The market retained its 6,339,840 rent deposit. See the [measured results](score.json) and [local client and trials](score.mjs).

## Which statements can change the result?

1. Both bettors sign the versioned opening. It binds the market address to both keys, stakes, terms digest, time windows, three publishers, three reviewers and three additional score sources. The keys are distinct. Distinct keys alone do not establish independent control.
2. Each designated source signs a native Solana transaction for its own row on this market. The score instruction contains the exact terms hash and two unsigned 64-bit scores in A, B order. The accepted window starts at the cutoff and excludes the resolution deadline. Repeating a score changes nothing. A second different score invalidates that source permanently for this wager. A correction requires a refund.
3. Publishers must match on the proposed ruling and evidence digest. Once challenged, the market uses the review pair and has no fallback to the original pair. The passing digest must be SHA-256 of the 32 terms-hash bytes followed by the two little-endian 64-bit scores. The program requires **all three** sources to supply the same ordered pair. It compares the scores itself and checks that the selected ruling agrees.
4. At or after the resolution deadline, anyone can finalize using the market account. Missing, disputed or contradictory evidence, a tie or an unsupported ruling returns both stakes and reserves. Any caller can deliver the two payments separately, in either order. Every release recomputes the decision, checks the destination and consumes its own marker.

This is a new program for new wagers. Its account is 1,120 bytes and its PDA tag is AUR6. V5 accounts, signatures and deployments cannot be migrated by replacing the binary. The [source](../../Foundra/AuraScoreMarket.lean) and [built program](../../build/aura-score-market.so) are for local research.

## What the theorems actually say

Let the true final scores under the agreed terms be x and y. Suppose **at least one of the three stored rows** is absent, invalidated or records precisely (x, y). No condition is imposed on reviewer honesty. For the modeled instruction layouts and stack pointer, every successful finalization and release then satisfies the following rule.

- A Yes award implies x > y. A No award implies y > x.
- The only other decision is a refund. In particular, silence prevents an award.
- Finalization cannot succeed before the resolution deadline. A successful release credits the recorded recipient with the exact entitlement, debits escrow by the same amount and moves its marker from 0 to 1. The theorem covers a zero-data recipient with any starting balance for which release succeeds.

The [score rule](../../Foundra/AuraScoreRule.lean) also proves that three matching correct scores with an eligible correct candidate and matching digest produce the correct decision. The [attestation proof](../../Foundra/AuraScoreAuth.lean) derives the signer, key, terms, window and row checks from a successful source handler. The [memory proof](../../Foundra/AuraScoreFrame.lean) shows the digest computation preserves serialized inputs. The [handler proofs](../../Foundra/AuraScoreSafety.lean) and [entrypoint proofs](../../Foundra/AuraScoreWire.lean) cover the decision and the balance changes.

**Why the assumption matters.** In the Lean counterexample `falseConsensus`, all three sources claim 1–3 and the candidate matches. The rule pays No. If the real score was 3–1, that is wrong. Signatures do not prove what happened in the stadium. One truthful source blocks a wrong award, while one silent or dissenting source can force a refund. Unanimity favors avoiding false awards over always naming a winner.

The proof assumes the row condition at each call, the agreed semantics of the match, valid Solana account serialization and runtime signer flags. It does not establish an end-to-end history from every possible funding transaction, a universal correspondence between the ELF and Lean, inclusion by validators or the independence or truth of external feeds. A funded caller, adequate rent reserves, and transaction inclusion are still required. The closed-form safety claim concerns successful instructions. The actual compilation and transaction tests below provide separate evidence.

## Reproduce from the repository root

Use Linux, Git, Python 3.12, the official Lean 4.36.0 toolchain through Elan and Node 24. The first two commands work offline with Lean installed.

```sh
sha256sum -c SHA256SUMS
python3 -B proof/score/reproduce.py --replay
npm ci --ignore-scripts
python3 -B proof/score/reproduce.py --experiment
```

The full command rebuilds the program from pinned LeanSVM sources, checks the ELF and export digests, verifies 25 named proofs and 4,108 declarations via leanchecker-paranoid and lean4lean, and repeats 44 local bank runs twice. The checker permits only Classical.choice, Quot.sound and propext. The 22 scenarios produced 3 Yes decisions, 2 No decisions and 17 refunds in each payment order. Each 44-run batch also checked 366 expected transaction rejections for unchanged market and bettor state. These are selected correctness cases, not live outcome frequencies.

| Artifact | SHA-256 |
| --- | --- |
| V6 sBPF program | `29f08e8129a9bee325d2eb7e6b73039dab7fb60e4da4a89c208f233041648d39` |
| Uncompressed Lean proof export | `8da28e7a51347b408d74cb9b83435c33f0cac20951f7c9a5e1a6a3da6dcaf45b` |
| Local bank results | `79081ba3886189d6d4b55ba8e03636c63b2218154ee702d1d1fe4f2a78b0912f` |

The V5 [signed counterexample](../independent/DISPUTES.md) uses a separate signed winner receipt. V6 tests use new source-signed score transactions. They illustrate the same decision problem with different evidence formats.
