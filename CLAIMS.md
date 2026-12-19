# Aura V11 · What the proof supports

**Foundra Labs LLC · Reproducible settlement research**

The nine-seat guard can refuse a wrong payment that the earlier rule allowed. If it accepts, its classification is correct **provided the true outcome fits the stated error model**. Even all nine reports can leave the money locked. A separate mathematical model counts how much additional evidence suffices to determine the outcome. No reserve-enabled payment program is included.

## Two decisions with different consequences

In both settings, the three possible results are Yes, No and Tie. Silence contributes no vote. The three original groups each contain three seats. Each erroneous seat counts once, even if every error comes from one source. The roster is fixed before observation.

- **Nine seats.** For the true outcome, up to five reports may disagree anywhere, or every disagreement must fall in at most two original groups. The program requires one compatible classification. That outcome must also be the only one with at least four votes. The ordinary account, funding and timing checks still apply.
- **Reserves.** The same alternatives apply across a larger fixed roster. Under the five-error alternative, reserve errors count toward five. Under the group alternative, all responding reserves must be correct. The decoder returns the only compatible classification without a vote threshold. It never transfers funds. Its assumptions do not guarantee participation.

## Check each claim

| Statement | Evidence | Scope |
|---|---|---|
| An accepted nine-seat classification is correct under the error model. | [Model.correct](Foundra/AuraFiveModel.lean), [fiveSafe and wrongRequiresSix](Foundra/AuraFiveBoundary.lean) | An accepted wrong classification would require at least six false reports spanning all three groups. The true outcome is an assumption in the proof. |
| A 5–4 split can force a safe rule to wait. | [mustWait and fiveAgreeHold](Foundra/AuraFiveBoundary.lean) | A deterministic rule restricted to those nine positions sees identical reports under opposite possible truths. A new, trusted fact changes the problem. |
| A rejected check blocks a supported freeze, finalization or release. | [rejectFreeze, rejectFinalize and rejectRelease](Foundra/AuraFiveSettlement.lean) | The modeled entrypoint returns an error and its original state. Fee charging, unrelated instructions and future upgrades are outside that conclusion. |
| The payment order can be reversed even if the bettor wallets are empty. | [bothOrders](Foundra/AuraFiveSequence.lean), [Funded](Foundra/AuraObservePayment.lean) | The theorem constructs both orders for an accepted, funded, frozen decisive market under the stated account and reserve conditions. Each side recovers its reserve. Only the winner receives the pot. It cannot force anyone to submit or include a transaction. |
| Eleven reports suffice in the target incident. | [early, earlyIff and tenAmbiguous](Foundra/AuraFiveReserve.lean) | Exactly five wrong primary reports span all three groups. The truth must still satisfy the model. Ten reports can be ambiguous. |
| Twelve reports suffice in every covered case. | [unique, sufficient, ambiguity and solvableIff](Foundra/AuraFiveReserve.lean) | With six Yes votes from two groups and five No votes elsewhere, either side can still be the true winner at eleven. This is a worst-case bound for rules seeing that ordered view. |
| If at most e positions are missing, the respective minimum roster sizes are 11 + e and 12 + e. | [Protects, Correct, earlyIff and solvableIff](Foundra/AuraFiveReserve.lean) | The roster has nine original positions plus 2 + e or 3 + e reserves. These are lower bounds for guarantees. Some views resolve earlier. |
| The V10 control paid the wrong side and V11 held 8,365,440 lamports. | [sharedExample](Foundra/AuraFiveBoundary.lean), [bank results](proof/five/bank.json) under shared-source | Lean proves the classification contrast. The balances come from a synthetic local LiteSVM test outside V10’s four-error guarantee. |
| Six false reports across all groups can fool V11. | [outsideModel](Foundra/AuraFiveSettlement.lean), [bank results](proof/five/bank.json) under outside-model | When Yes is true and all three groups report No, No, Yes, Lean shows that the guard accepts No. The compiled local program actually paid No. |

## A tie can still wait

Try **Tie, Tie, Tie · No, No, Yes · No, Yes, Yes**. Tie is compatible because the first group has no contradiction. Six reports contradict Yes and six contradict No, in each case across all three groups. Tie is the only remaining answer, but it has just three votes. The nine-seat guard refuses settlement. The reserve decoder with all reserves silent classifies Tie.

The [supplemental Lean file](Foundra/AuraFiveClaimChecks.lean) proves three facts about this view, including rejection on any supported release carrying these rows. The [independent count](examples/check-headlines.mjs) finds 162 nine-seat patterns where a unique answer fails the vote requirement, including 54 ties. The original [95-term export](proof/five/reproduce.py) and the three supplemental terms are checked separately.

## What would be an overclaim?

Signatures and receipts associate data with keys. They cannot establish distinct humans, genuine independent sources or the real score. The model classifies the event under its assumptions. The tests make no prediction about the frequency of those assumptions in real markets. Even an exhaustive enumeration of this finite input alphabet leaves real-world observations, transaction inclusion and universal compiled execution equivalence open. No claim to a first invention, patentability or a deployed upgrade follows from these results.

## Reproduce the audit

Follow the [setup and commands](README.md). Run `node examples/check-headlines.mjs` to check reported figures, the tie example and recorded balances. Run `node examples/check.mjs` for the independent reserve comparison. The main replay checks the original Lean export and the enumerations. The supplemental replay checks the three additional theorems. The full build and experiment regenerate the executables and run the local banks twice. For assumptions, counterexamples and exact measurements see the [full findings](proof/five/README.md).
