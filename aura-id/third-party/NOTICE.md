# Third-party notices for Aura ID

[Foundra/PercolatorVote.lean](../../Foundra/PercolatorVote.lean) incorporates the following Apache License 2.0 sources.

## Percolator Lean

Copyright 2026 percolator-lean contributors. [Original license](percolator-lean-LICENSE.txt).

The source is [Percolator/GovernanceModule.lean at aebfd1613e3a25448cb98afb327f73d6caba731e](https://github.com/aeyakovenko/percolator-lean/blob/aebfd1613e3a25448cb98afb327f73d6caba731e/Percolator/GovernanceModule.lean). Aura uses `GErr.aliased` (lines 58–59), `checkSized` (128–133) and `strictMajority` (226–229) under the `Foundra.PercolatorVote` namespace.

## LeanSVM

Copyright 2026 lean-svm contributors. [Original license](lean-svm-LICENSE.txt).

The source is [LeanSVM/Verify/TypedMath.lean at 4adb20215015b1354388cfd75c846be76947b049, lines 51–52](https://github.com/aeyakovenko/lean-svm/blob/4adb20215015b1354388cfd75c846be76947b049/LeanSVM/Verify/TypedMath.lean#L51-L52). Aura includes `maxU64` alongside the majority function for compatibility with [the pinned LeanSVM compiler](https://github.com/aeyakovenko/lean-svm/tree/b76768fa32c62ffe2e8287149e5814f7fe3cf041).

## Adaptation

Aura extracts those definitions into a standalone module with a smaller import set and preserves their function bodies. Its council supplies the number of ballots cast for both majority denominators. Each eligible seat carries one vote. Aura adds its own majority theorem and counts the circles whose removal would change the result, including changes to or from a tie. The advisory module has no token escrow or cross-program calls.
