import LeanSVM.Input

open LeanSVM

namespace Foundra.AuraMatch

def quote (pot yesCap noCap : Nat) : Option (Nat × Nat) :=
  let yes := max 1 (pot - noCap)
  let no := pot - yes
  if yes ≤ yesCap ∧ 0 < no ∧ no ≤ noCap then some (yes, no) else none

theorem quoteConservesPot {pot yesCap noCap yes no : Nat}
    (filled : quote pot yesCap noCap = some (yes, no)) :
    0 < yes ∧ yes ≤ yesCap ∧ 0 < no ∧ no ≤ noCap ∧ yes + no = pot := by
  let y := max 1 (pot - noCap)
  change (if y ≤ yesCap ∧ 0 < pot - y ∧ pot - y ≤ noCap then some (y, pot - y) else none) = some (yes, no) at filled
  by_cases fits : y ≤ yesCap ∧ 0 < pot - y ∧ pot - y ≤ noCap
  · rw [ite_eq_left fits] at filled
    have equal := Option.some.inj filled
    simp only [Prod.mk.injEq] at equal
    obtain ⟨rfl, rfl⟩ := equal
    have positive : 0 < y := by dsimp [y]; omega
    omega
  · rw [ite_eq_right fits] at filled
    contradiction

theorem quoteExactlyWhenCapsCross (pot yesCap noCap : Nat) :
    (quote pot yesCap noCap).isSome = true ↔ 2 ≤ pot ∧ 0 < yesCap ∧ 0 < noCap ∧ pot ≤ yesCap + noCap := by
  let y := max 1 (pot - noCap)
  change (if y ≤ yesCap ∧ 0 < pot - y ∧ pot - y ≤ noCap then some (y, pot - y) else none).isSome = true ↔ _
  by_cases fits : y ≤ yesCap ∧ 0 < pot - y ∧ pot - y ≤ noCap
  · have feasible : 2 ≤ pot ∧ 0 < yesCap ∧ 0 < noCap ∧ pot ≤ yesCap + noCap := by dsimp [y] at fits; omega
    rw [ite_eq_left fits]
    simp [feasible]
  · have impossible : ¬ (2 ≤ pot ∧ 0 < yesCap ∧ 0 < noCap ∧ pot ≤ yesCap + noCap) := by
      intro feasible
      apply fits
      dsimp [y]
      omega
    rw [ite_eq_right fits]
    simp [impossible]

/-- Return the cheapest positive Yes stake that gives No a stake within its cap. -/
def quoteEntrypoint (input : Ptr) : SolanaM Unit := do
  let count ← Input.numAccounts input
  SolanaM.require (count == 0) Err.invalidArgument
  let (ix, _) ← Input.parse0 input
  SolanaM.require (ix.len == 24) Err.invalidInstructionData
  let pot ← loadU64 ix.ptr 0
  let yesCap ← loadU64 ix.ptr 8
  let noCap ← loadU64 ix.ptr 16
  let yes := if pot > noCap then pot - noCap else 1
  SolanaM.require (yes <= yesCap && yes < pot) Err.invalidArgument
  let no := pot - yes
  SolanaM.require (no <= noCap) Err.invalidArgument
  let result ← stackAlloc 16
  storeU64 result 0 yes
  storeU64 result 8 no
  setReturnData result 16

end Foundra.AuraMatch
