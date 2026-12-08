import LeanSVM.Input

set_option warningAsError true

open LeanSVM

namespace Foundra.PositionTrading

abbrev outsideTradingWindow : UInt64 := 1

@[inline] def requireFill (openSlot closeSlot expiry now sequence quotedSequence ask quotedPrice : UInt64) : SolanaM Unit :=
  if sequence ≠ quotedSequence ∨ ask ≠ quotedPrice ∨ ask = 0 then
    SolanaM.fail Err.invalidInstructionData
  else if now < openSlot ∨ closeSlot ≤ now ∨ expiry ≤ now then
    SolanaM.fail outsideTradingWindow
  else
    SolanaM.pure ()

theorem staleOrderCannotFill (openSlot closeSlot expiry now sequence quotedSequence ask quotedPrice : UInt64)
    (s : SvmState) (stale : sequence ≠ quotedSequence) :
    requireFill openSlot closeSlot expiry now sequence quotedSequence ask quotedPrice s =
      .err Err.invalidInstructionData s := by
  simp [requireFill, stale, SolanaM.fail]

theorem fillRequiresWindowAndExactPrice (openSlot closeSlot expiry now sequence quotedSequence ask quotedPrice : UInt64)
    (s next : SvmState) (h : requireFill openSlot closeSlot expiry now sequence quotedSequence ask quotedPrice s = .ok () next) :
    openSlot ≤ now ∧ now < closeSlot ∧ now < expiry ∧ sequence = quotedSequence ∧ ask = quotedPrice ∧ ask ≠ 0 ∧ next = s := by
  by_cases invalid : sequence ≠ quotedSequence ∨ ask ≠ quotedPrice ∨ ask = 0
  · simp [requireFill, invalid, SolanaM.fail] at h
  by_cases closed : now < openSlot ∨ closeSlot ≤ now ∨ expiry ≤ now
  · simp [requireFill, invalid, closed, SolanaM.fail] at h
  simp [requireFill, invalid, closed, SolanaM.pure] at h
  simp only [not_or, Decidable.not_not] at invalid closed
  exact ⟨UInt64.not_lt.mp closed.1, UInt64.not_le.mp closed.2.1, UInt64.not_le.mp closed.2.2,
    invalid.1, invalid.2.1, invalid.2.2, h.symm⟩

-- Tests call the compiled guard with explicit slot and order inputs. A live fill must read
-- those inputs from the clock and the program-owned market and ask accounts.
def checkEntrypoint (input : Ptr) : SolanaM Unit := do
  let count ← Input.numAccounts input
  SolanaM.require (count == 0) Err.invalidArgument
  let (ix, _) ← Input.parse0 input
  SolanaM.require (ix.len == 64) Err.invalidInstructionData
  let openSlot ← loadU64 ix.ptr 0
  let closeSlot ← loadU64 ix.ptr 8
  let expiry ← loadU64 ix.ptr 16
  let now ← loadU64 ix.ptr 24
  let sequence ← loadU64 ix.ptr 32
  let quotedSequence ← loadU64 ix.ptr 40
  let ask ← loadU64 ix.ptr 48
  let quotedPrice ← loadU64 ix.ptr 56
  requireFill openSlot closeSlot expiry now sequence quotedSequence ask quotedPrice

end Foundra.PositionTrading
