import Foundra.AuraEnforceGuard

/-! Recompute compatibility from all nine on-chain slots. Every nonempty
    classification other than the candidate is a mismatch. An entirely
    absent triad can still be the unaffected triad, so it counts as clean.
    No certificate, disqualification list or operator input is accepted. -/
set_option warningAsError true
open LeanSVM
namespace Foundra.AuraFive

open AuraEnforce (triad)

@[noinline] def feasible (event : AccountView) (candidate : UInt64) : SolanaM Bool := do
  let a ← AccountView.readDataU64 event 384
  let b ← AccountView.readDataU64 event 416
  let c ← AccountView.readDataU64 event 448
  let x := triad a b c candidate
  let d ← AccountView.readDataU64 event 480
  let e ← AccountView.readDataU64 event 512
  let f ← AccountView.readDataU64 event 544
  let y := triad d e f candidate
  let g ← AccountView.readDataU64 event 576
  let h ← AccountView.readDataU64 event 608
  let i ← AccountView.readDataU64 event 640
  let z := triad g h i candidate
  return x + y + z <= 5 || x == 0 || y == 0 || z == 0

@[noinline] def guard (event : AccountView) : SolanaM Unit := do
  let w ← AuraObserveEvent.tally event
  let yes ← feasible event DirectRange.paidYes
  let no ← feasible event DirectRange.paidNo
  let tie ← feasible event AuraChallengeMarket.refundedDispute
  SolanaM.require (w != 0 && (yes == (w == DirectRange.paidYes)) &&
    (no == (w == DirectRange.paidNo)) && (tie == (w == AuraChallengeMarket.refundedDispute)))
    Err.invalidAccountData

end Foundra.AuraFive
