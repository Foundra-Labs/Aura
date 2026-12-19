# Aura V11 | Five false reports across three groups

In a synthetic test, five observers using distinct keys and earned seats endorsed reports tied to different rescalings of one wrong scoreboard. The reports came from all three groups. In the local replay, **V10 paid the wrong bettor. V11 left all 8,365,440 lamports in escrow.**

The nine-seat Solana prototype protects against that mistake. The separate reserve model proves how much new evidence guarantees a decision. In this specific incident **11 responses suffice to classify the result**. The worst covered case requires **12 responses**. Extra seats are assumed in the model. It cannot send money. Both results depend on the error assumptions below. No production program or public site was changed.

[Open the offline explorer](explorer.html) to change the votes or replay the examples. It uses synthetic events and sends no transactions.

## What nine seats can establish

The real result of the test match was 3–1, so Yes should receive the pot. Five seats reported 1–3. Three reported 3–1. The last seat was silent.

| Group A | Group B | Group C | Possible truth under V10 | Possible truth under V11 |
|---|---|---|---|---|
| No, No, Yes | Yes, No, No | No, Yes, missing | No | Yes or No |

If Yes won, five reports were false. If No won, three were false. Either story fits the expanded assumptions. Even a ninth report for Yes leaves a 5–4 split. A rule using just these reports sees identical evidence in both worlds. Paying either bettor or refunding a supposed tie would be wrong in at least one world. In [the boundary proofs](../../Foundra/AuraFiveBoundary.lean), `mustWait` establishes this limit for any deterministic rule that always decides correctly when it acts.

The [program](../../Foundra/AuraFive.lean) checks the following rule before it locks the event, finalizes the market and releases funds to **each** wallet.

1. Test Yes, No and Tie separately. Ignore missing seats. Keep an outcome if at most five published reports contradict it, **or** some original group contains no contradictory report. A silent group can be the unaffected group.
2. Require exactly one possible outcome. The original vote rule must also select it as the only outcome supported by four or more observations.
3. If either check fails, reject the supported call and preserve the modeled program state. Transaction fees are separate. Late reports can fill unused seats while the event is open. The passage of time cannot turn an unknown result into a tie. A tie must also pass the vote test. If it does and both releases succeed, the parties recover their stakes and reserves. See [a tie that stays pending](../../CLAIMS.md).

V11 changes which explanations the program must consider. The bettor, observer and caller cannot select a preferred set of failures. The tested settlement entrypoint has no override instruction for an official, token holder or DAO. Even when all nine seats report, funds can remain locked indefinitely.

### Five errors can still leave one answer

Consider **Yes, No, Tie** in each of the first two groups and **Yes, Yes, No** in the third. Four Yes reports agree with the stipulated test result. Three No and two Tie reports are false. No has six contradictions and Tie has seven. Every group contradicts both alternatives. Only Yes fits, and the compiled V11 program paid Yes in our local test. V10 excluded every possibility and waited.

[Lean proves](../../Foundra/AuraFiveBoundary.lean) the exact difference. For nine reports including silent positions, V11 defers an accepted V10 decision exactly when a different truth also fits V11. Every new decision has four supporting reports, five disagreements, no absences and no compatible V10 outcome. This explains why widening the set of possible failures can both delay payments and unlock some correct ones.

## How the reserve model breaks the deadlock

[The separate Lean decoder](../../Foundra/AuraFiveReserve.lean) keeps the original three groups. Additional observers occupy fixed positions chosen before the event. The decoder sees only the reports. It has no input telling it the truth, which seats failed or which assumption applies.

An outcome is possible if either condition holds.

- At most five reports are false across **all** positions, including reserves.
- All false reports are confined to at most two original groups. In this case every responding reserve must be correct.

These are alternative explanations. Six errors in two primary groups plus a wrong reserve exceed the guarantee. The decoder returns the sole possible outcome and otherwise waits. It omits the old four-vote veto. It is executable Lean with a separate simulator. **The Solana prototype has nine seats and cannot yet take reserve reports.**

| Original reports | Reserve reports | Responses | Result from the reserve decoder |
|---|---|---:|---|
| Five No, three Yes, one missing | Two Yes | 10 | Pending |
| Same eight | Three Yes | 11 | Yes |
| Five No, four Yes | One Yes | 10 | Pending |
| Same nine | Two Yes | 11 | Yes |
| Six Yes in groups A and B, three No in C | Two No | 11 | Pending |
| Same nine | Three No | 12 | No |

**Why 11 works for the five-report incident.** If exactly five primary reports are false and span all three groups, the second explanation is impossible for the truth. All five allowed errors have already occurred. At 11 responses at least six reports support the truth, including at least one reserve. A rival outcome has six or more contradictions and a reserve contradicts it. Neither explanation can sustain it. At ten, a 5–5 split can still fit opposite outcomes.

**Why 12 is sometimes necessary.** In the last two rows, six Yes reports might all be wrong because they come from two groups. At 11 responses the five No reports could also all be wrong. A sixth No eliminates the latter explanation. More generally, two distinct truths would need at least one disagreement per response between them. If one has at most five errors and the other at most six, they cannot explain 12 responses. If both have six, both require every reporting reserve to agree with them, which is impossible.

Let `e` be the maximum number of missing reports anywhere and `r` the number of reserved positions in addition to nine primaries.

| Lean result | Safety and required decisions | Minimum precommitted seats |
|---|---|---:|
| `Reserve.earlyIff` | Safe in every covered world, decides whenever five false primary reports span all three groups | 11 + e |
| `Reserve.solvableIff` | Decides correctly in every covered world | 12 + e |
| `Reserve.fiveOnly` | Separate binary comparison in AuraObserveLimit with up to five errors anywhere | 11 + e |

Each bound is necessary and sufficient for the stated task. With one potential absence, 12 seats cover the target incident and 13 guarantee a decision in every allowed case. A threshold here is a worst-case guarantee. The decoder may recognize the only possible result sooner. Precommitting observers does not guarantee their availability.

## What the evidence proves

The roster fixes nine positions, three Council boards and three Aura Earned records. Each seat uses two prior recount jobs. A wallet submits the observation. An Aura ID credential and a separate capture key endorse a digest bound to the program, event, wallet, terms, score, sample and Proof of Touch receipt heads. The journal rejects duplicate sample IDs, repeated observation heads and overwrites. The [disclosure verifier](receipts.mjs) checks signatures, opens the receipts and compares frames off chain.

In the shared-source experiment, seats 1, 2, 5, 6 and 7 used five rescalings of one synthetic scoreboard. The sample IDs were distinct. We generated them from the same image. The off-chain verifier recovered matching normalized pixels. The on-chain rule needed no image detector to refuse the payout. A valid signature binds a statement to a signing key. It cannot establish a unique person, physical independence or the real score.

| Scope | What Lean checks |
|---|---|
| [Classification](../../Foundra/AuraFiveBoundary.lean) | `fiveSafe`, `finalizeFive` and `releaseFive` cover up to five false reports for any reason. `wrongRequiresSix` shows an incorrect accepted classification needs at least six contradictions to truth spread across all three groups. |
| [Provenance model](../../Foundra/AuraFiveModel.lean) | `auditIff` proves equivalence to the explicit audit over allowed failure sets. `pairedCorrect` assumes the roster, signed rows and capture match, and a sound signing path only endorses the truth or abstains. A seat is exposed if both paths can fail. |
| [Account reads](../../Foundra/AuraFiveGuardProof.lean) and [instructions](../../Foundra/AuraFiveWire.lean) | The fixed-width computation implements the predicate on the stored words. A rejected guard leaves memory unchanged. |
| [Settlement](../../Foundra/AuraFiveSettlement.lean) and [payments](../../Foundra/AuraFiveSequence.lean) | Denial blocks locking, finalizing and releasing on supported inputs. For a funded, frozen and accepted decisive outcome with the true result covered, both payment orders preserve rent, conservation and the two release markers even with empty bettor wallets. |
| [Captured example](../../Foundra/AuraFiveWitness.lean) | A separate late-report example goes from 5–3 pending to 6–3 Yes at slot 1,040. Both payment orders credit 1,050,240 lamports to Yes and 650,240 to No. Only Yes receives the 400,000 pot. Each receives its own reserve and 6,664,960 remains for rent. |

**Where the guarantee ends.** If No, No, Yes appears in all three groups while Yes is true, V11 can pay No. Lean proves the incorrect classification is accepted in `Settlement.outsideModel`. The compiled program paid No in the local bank test. There is no unconditional way to infer an external fact when the entire observation process can be wrong. The proof classifies outcomes. It permits differences in the exact score. It assumes the agreed event, authentic account and report correspondence, specified signing behavior where used, and the stated execution and funding conditions. It cannot guarantee a transaction submitter, fees, inclusion, a working sensor or actual independence.

## Reproducible checks

The [nine-seat comparison](grid.mjs) tests all 4⁹ ordered patterns over Yes, No, Tie and missing. It compares the compact calculation to explicit failure sets. A world pairs a pattern with one possible true outcome, counted once regardless of how many failure sets explain it. These are counts from enumeration, with no probability distribution assumed.

| Measurement | Result |
|---|---:|
| Nine-seat patterns | 262,144 |
| Worlds covered by V11 | 591,360 |
| Incorrect decisions by V10 under the expanded assumptions | 52,650 |
| Incorrect decisions by V11 under those assumptions | 0 |
| Exactly five false primary reports across all three groups | 165,888 |
| Such worlds where the simulator selects the correct outcome | 6,318 |
| Such worlds with all five giving the same false answer | 10,368, all held |
| V10 decisions deferred by V11 | 46,656 |
| V11 pending patterns | 218,455 |

Of the pending patterns, 216,781 have multiple explanations, 1,512 have none and 162 have only one but fail the existing vote requirement. See [the full breakdown](grid.json).

The [reserve simulation](reserve.mjs) exhausts all 4¹² patterns against 795 generating failure sets and their subsets. In [the recorded counts](reserve.json), 16,777,216 patterns yield 19,525,632 covered worlds and zero incorrect decisions. At exactly 11 responses, it correctly decides all 72,576 target worlds, including all 4,536 with five identical false reports. Other configurations at 11 still leave 216 covered worlds unresolved. At 12 it decides all 106,515 covered worlds.

The [native bank experiment](bank.mjs) uses LiteSVM and synthetic Council histories. Each batch runs 16 V11 scenarios and five matched V10 controls in both payment orders. The controls use the same synthetic address, signed V11 terms and identical pre-lock market, journal and event data. They isolate code behavior in independent local histories. V10 recorded an incorrect No, Yes and Tie, each of which V11 held. V11 also delayed a correct V10 payment and correctly settled the mixed five-error case.

Each repeated batch checks 42 banks and 7,476 expected transaction rejections, 5,682 on V11. Tests include forced locks and stale release attempts on injected states. Rejection checks compare account data and balances excluding the fee payer. The largest transaction is 994 bytes. The [bank results](bank.json), [captured accounts](witness.json) and [disclosure audit](audit.json) are pinned by digest. Replay uses the original synthetic signatures. Issuing fresh signatures changes the fixture.

### Run the checks

Use Linux with Elan, Lean 4.36.0, Python 3.12 and Node 24. From the extracted archive root, verify the manifest and replay the archived proof. With the pinned Lean toolchain installed, this path needs no npm install, RPC, wallet or network access.

```sh
sha256sum -c SHA256SUMS
python3 -B proof/five/reproduce.py --replay
```

To also rebuild all three programs from source and run both batches of bank tests, use Git and npm. The archive contains the pinned Lean-SVM Git bundle. npm needs either its package cache or network access.

```sh
npm ci --ignore-scripts
python3 -B proof/five/reproduce.py --experiment
```

The [verification script](reproduce.py) checks 95 named proof terms and the axiom set, then runs `leanchecker-paranoid` and `lean4lean`. The only axioms are `Classical.choice`, `Quot.sound` and `propext`. A full build reproduces the proof export and ELF hashes. The V11 sBPF v3 ELF has 4,726 instructions and 38,144 bytes. Lean-SVM reports lowering, optimization and refinement certificates with 631 verified optimization steps. These checks and native simulations do not establish universal equivalence between every Solana runtime execution and the Lean model.

| Artifact | SHA-256 |
|---|---|
| Uncompressed Lean export | `bd2009ef1a70359366593f95ac97c9f2ca837027c261a6cd104433735c7e359b` |
| V11 executable | `3da7d517dcdc322da1b84c661df58311bad3c5b556e02ca0f5fdd9a0a9c05a33` |
| Bank results | `c99583e5693c7d48460a0075d8c2f064e16159e2d5c1206e0223114ac553ab71` |

All addresses and signing identities in this package are public test fixtures. Never fund them.
