# When does Aura pay the correct prediction?

**V5 settles a dispute according to the recorded reviews. A matching pair can be wrong about the event.** We tested this distinction with a signed sports result and identical wager terms. This supplement covers the program that exists, a separate reference rule for checking predictions, and the conditions needed to connect them.

## A controlled test with one signed result

In a local test, the prediction was that Team A would win a synthetic game. The precommitted contract fixed Team A, the official source key, event, edition, revision and publication window. The source signed a final win for A. We kept the same contract, source receipt, program, parties, proposed Yes ruling and challenged No ruling in two fresh LiteSVM banks. Both rulings named the same receipt digest. Only the two review choices changed.

| Review votes | V5 actually paid | Yes credit | No credit | Separate reference policy |
| --- | --- | ---: | ---: | --- |
| Yes, Yes | Yes | 1,050,240 | 650,240 | Approve Yes |
| No, No | No | 650,240 | 1,050,240 | Refund 770,240 to Yes and 930,240 to No |

All credits include the recipient’s own reserve, in lamports. The signed observation, keys and balances are synthetic. There was no live wager. See [the test](signed.mjs) and [measurements](signed.json). The source-verification step rejected edits to the signature-covered result or to the committed terms.

The separate rule uses the observed terms commitment, verifies the source signature and evaluates the prediction in Lean. For the ten test inputs, a sole valid final result identified the winner. Identical repeated evidence was accepted. Missing results, contradictory results in either order, an incorrect revision, an observation outside the window, an unfinished game and a draw led to a refund. The additional review check requires agreement on that exact outcome and evidence digest. The V5 executable does **not** call this rule. An independent check alone cannot prevent someone else submitting a V5 settlement.

## What Lean establishes

- **Decision.** [Errors.lean](Errors.lean) characterizes successful disputed finalization. Both deadlines must have arrived. A review pair requires the same verdict and all 32 digest bytes. No matching pair means both stakes become refundable. Early finalization preserves all serialized account bytes. Clock scratch space can differ.
- **Recorded evidence.** [ReviewWrites.lean](ReviewWrites.lean) proves valid review tags survive successful reports, challenges and reviews from an initially empty set of tags. It assumes normal entrypoint parsing and preservation of those words between inputs. It does not establish external authenticity.
- **Payments.** [Resolution.lean](Resolution.lean) constructs a finalization and both subsequent unsigned recipient instructions in either order for a funded, valid, live dispute at the deadline. It derives Yes, No, Void or unresolved from the stored record. Each payment goes to its selected original address, consumes its marker and preserves the remaining liability. The market retains at least record rent. [Delivery.lean](Delivery.lean) also covers arbitrary zero-data wallet balances with room for the credit. Reserves must cover current rent. [Example.lean](Example.lean) checks that the premises hold for the silent-review market in [silent.json](silent.json) and derives the exact 770,240 and 930,240 credits. The source input is reconstructed from captured fields, not a full validator memory capture.
- **Rollback.** [Ledger.lean](Ledger.lean) proves that committing a failed transaction in the pinned Solana bank model discards tentative output writes. The market and the two recipients are unchanged when they are separate from the fee payer and durable nonce. The successful commit bridge assumes a valid admitted transaction and that runtime output fields match the source. No universal compiled-execution proof is claimed.
- **Correctness relative to an external result.** [Truth.lean](Truth.lean) treats a correct ruling as an independently established verdict and digest. If at least two slots either abstain or record that correct pair, no contrary award is possible. Two complete correct votes force the exact credits in either order. With abstentions, a refund is still possible. A deterministic mechanism with the same observed input in two possible worlds with opposite winners cannot guarantee the right winner in both.
- **Evidence policy.** [OracleRule.lean](OracleRule.lean) defines reference rules for a participant win and a minimum transaction count in the first finalized block of a committed 64-slot window. [Boundary.lean](Boundary.lean) proves an award approved by the additional check corresponds to a unique admissible result and V5’s actual source-level payouts. If the required agreement is absent, the reference credits are the original stakes plus reserves. Missing or conflicting evidence cannot choose a winner under this policy.

## What still has to be trusted

A source can publish a false result or omit a correction. The verifier requires the actual committed terms, the complete applicable evidence set, authentic records and the agreed definition of finality. The sports demonstration authenticates a test issuer. The block rule assumes the caller has independently authenticated the chain and finalized observations. No signature proves that the issuer is truthful.

The reference check needs enforcement on every award path in a future on-chain program before it can protect live wagers. Both challenged and unchallenged paths would need to bind the same rule and evidence to signed terms. A fee-paying submitter and transaction inclusion remain necessary. V5 is a local research prototype. The release changes no existing wager.

## Reproduce

From the extracted archive root on Linux, use Elan with the official Lean 4.36.0 toolchain, Python 3.12, Git and Node 24. The first two commands check the files, both ELF hashes and the complete exported proof without requiring npm or internet access once the toolchain is installed.

```sh
sha256sum -c SHA256SUMS
python3 -B proof/independent/disputes.py --replay
npm ci --ignore-scripts
python3 -B proof/independent/disputes.py --experiment
```

Full verification rebuilds both ELFs and the two Lean exports, checks both negative controls and the allowed axiom set, and passes the 97 named proof terms to leanchecker-paranoid and lean4lean. It also runs 13 program and keeper tests, the original 120 matched bank runs, the [130 review runs](verdicts.json), one separate silent input capture, and the two fixed-receipt bank runs described above. The original [technical note](FINDINGS.md) covers the initial 31-proof subset.

The review experiment covered all 64 ordered triples of abstention, Yes, No and Void with one fixed receipt per verdict. Each triple ran twice, once per payment order. Ten triples produced Yes, ten No, ten Void and 34 no-quorum refunds. Two more runs checked different No digests, with both orders refunding. These are controlled test cases, not estimates of live failure rates.

The command with `--replay` reads the archived terms. Omit `--replay` to rebuild and run the signed reference-policy comparison. The source-only repository also needs `npm run build:aura-challenge-market` and `npm run build:aura-independent-market` before the experiments if the two files in `build/` are absent.
