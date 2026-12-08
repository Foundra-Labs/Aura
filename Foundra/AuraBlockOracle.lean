import Init.Omega
import LeanSVM.Input

set_option warningAsError true

open LeanSVM

namespace Foundra.AuraBlockOracle

/-- Read a complete 64-slot window starting at the cutoff. A valid first block
    inside the window has a parent before the cutoff. -/
@[inline] def validWindow (cutoff finalizedThrough blockSlot parentSlot : UInt64) : Bool :=
  cutoff > 0 && cutoff ≤ finalizedThrough && finalizedThrough - cutoff ≥ 63 &&
    cutoff ≤ blockSlot && blockSlot - cutoff ≤ 63 && parentSlot < cutoff

/-- Return 1 for Yes and 2 for No. An exact threshold match is Yes. -/
@[inline] def verdictCode (transactionCount minimumTransactions : UInt64) : UInt64 :=
  if minimumTransactions ≤ transactionCount then 1 else 2

def evaluate (cutoff finalizedThrough blockSlot parentSlot transactionCount minimumTransactions : UInt64) :
    Option UInt64 :=
  if validWindow cutoff finalizedThrough blockSlot parentSlot
    then some (verdictCode transactionCount minimumTransactions) else none

/-- Subtraction in the runtime gate is guarded. Its result is exactly the
    mathematical, inclusive window even near the unsigned slot limit. -/
theorem validWindowExactly (cutoff finalizedThrough blockSlot parentSlot : UInt64) :
    validWindow cutoff finalizedThrough blockSlot parentSlot = true ↔
      0 < cutoff.toNat ∧ cutoff.toNat + 63 ≤ finalizedThrough.toNat ∧
      cutoff.toNat ≤ blockSlot.toNat ∧ blockSlot.toNat ≤ cutoff.toNat + 63 ∧ parentSlot.toNat < cutoff.toNat := by
  simp only [validWindow, Bool.and_eq_true, decide_eq_true_eq, and_assoc]
  constructor
  · rintro ⟨positive, through, complete, start, finish, parent⟩
    have throughNat := UInt64.le_iff_toNat_le.mp through
    have startNat := UInt64.le_iff_toNat_le.mp start
    have completeNat := UInt64.le_iff_toNat_le.mp complete
    have finishNat := UInt64.le_iff_toNat_le.mp finish
    rw [UInt64.toNat_sub_of_le _ _ through] at completeNat
    rw [UInt64.toNat_sub_of_le _ _ start] at finishNat
    change 63 ≤ finalizedThrough.toNat - cutoff.toNat at completeNat
    change blockSlot.toNat - cutoff.toNat ≤ 63 at finishNat
    exact ⟨UInt64.lt_iff_toNat_lt.mp positive, by omega, startNat, by omega, UInt64.lt_iff_toNat_lt.mp parent⟩
  · rintro ⟨positive, complete, start, finish, parent⟩
    have through : cutoff ≤ finalizedThrough := UInt64.le_iff_toNat_le.mpr (by omega)
    have block : cutoff ≤ blockSlot := UInt64.le_iff_toNat_le.mpr start
    refine ⟨UInt64.lt_iff_toNat_lt.mpr positive, through, ?_, block, ?_, UInt64.lt_iff_toNat_lt.mpr parent⟩
    · apply UInt64.le_iff_toNat_le.mpr
      rw [UInt64.toNat_sub_of_le _ _ through]
      change 63 ≤ finalizedThrough.toNat - cutoff.toNat
      omega
    · apply UInt64.le_iff_toNat_le.mpr
      rw [UInt64.toNat_sub_of_le _ _ block]
      change blockSlot.toNat - cutoff.toNat ≤ 63
      omega

theorem evaluatesYesExactly (cutoff finalizedThrough blockSlot parentSlot transactionCount minimumTransactions : UInt64) :
    evaluate cutoff finalizedThrough blockSlot parentSlot transactionCount minimumTransactions = some 1 ↔
      validWindow cutoff finalizedThrough blockSlot parentSlot = true ∧ minimumTransactions ≤ transactionCount := by
  by_cases ready : validWindow cutoff finalizedThrough blockSlot parentSlot
  · by_cases reaches : minimumTransactions ≤ transactionCount <;> simp [evaluate, verdictCode, ready, reaches]
  · simp [evaluate, ready]

theorem evaluatesNoExactly (cutoff finalizedThrough blockSlot parentSlot transactionCount minimumTransactions : UInt64) :
    evaluate cutoff finalizedThrough blockSlot parentSlot transactionCount minimumTransactions = some 2 ↔
      validWindow cutoff finalizedThrough blockSlot parentSlot = true ∧ transactionCount < minimumTransactions := by
  by_cases ready : validWindow cutoff finalizedThrough blockSlot parentSlot
  · by_cases reaches : minimumTransactions ≤ transactionCount
    · simp [evaluate, verdictCode, ready, reaches]
    · have below := UInt64.not_le.mp reaches
      simp [evaluate, verdictCode, ready, reaches, below]
  · simp [evaluate, ready]

theorem rejectsInvalidWindow (cutoff finalizedThrough blockSlot parentSlot transactionCount minimumTransactions : UInt64)
    (invalid : validWindow cutoff finalizedThrough blockSlot parentSlot = false) :
    evaluate cutoff finalizedThrough blockSlot parentSlot transactionCount minimumTransactions = none := by
  simp [evaluate, invalid]

/-- Stateless evaluator. The caller supplies observations of finalized block data
    after verifying the source, and separately handles publisher reports and settlement. -/
def evaluateEntrypoint (input : Ptr) : SolanaM Unit := do
  SolanaM.require ((← Input.numAccounts input) == 0) Err.invalidArgument
  let (ix, _) ← Input.parse0 input
  SolanaM.require (ix.len == 48) Err.invalidInstructionData
  let cutoff ← loadU64 ix.ptr 0
  let finalizedThrough ← loadU64 ix.ptr 8
  let blockSlot ← loadU64 ix.ptr 16
  let parentSlot ← loadU64 ix.ptr 24
  let transactionCount ← loadU64 ix.ptr 32
  let minimumTransactions ← loadU64 ix.ptr 40
  SolanaM.require (validWindow cutoff finalizedThrough blockSlot parentSlot) Err.invalidArgument
  let result ← stackAlloc 8
  storeU64 result 0 (verdictCode transactionCount minimumTransactions)
  setReturnData result 8

example : evaluate 100 163 100 99 15 15 = some 1 := by decide
example : evaluate 100 163 163 99 15 16 = some 2 := by decide
example : evaluate 100 162 100 99 15 15 = none := by decide
example : evaluate 100 164 164 99 15 15 = none := by decide
example : evaluate 100 163 101 100 15 15 = none := by decide
example : evaluate 18446744073709551553 18446744073709551615 18446744073709551553 0 15 15 = none := by decide

end Foundra.AuraBlockOracle
