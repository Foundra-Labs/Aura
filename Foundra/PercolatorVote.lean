/-
  Includes portions of Percolator.GovernanceModule (aebfd1613e3a25448cb98afb327f73d6caba731e)
  and LeanSVM.Verify.TypedMath (4adb20215015b1354388cfd75c846be76947b049).
  Copyright 2026 percolator-lean contributors
  Copyright 2026 lean-svm contributors
  Licensed under Apache-2.0. See aura-id/third-party/NOTICE.md for sources and changes.

  Adapted for Aura's pinned LeanSVM. Only active ID votes contribute to the advisory
  majority. No escrow, token weights, external calls or authority over a market.
-/
import LeanSVM.Input

set_option warningAsError true

open LeanSVM

namespace Foundra.PercolatorVote

-- Percolator/GovernanceModule.lean, lines 58–59, 128–133 and 226–229.
namespace GErr
  def aliased       : UInt64 := 700
end GErr

/-- A distinct, writable account owned by `progId` with the exact size (any magic). -/
def checkSized (acc : AccountView) (progId : Ptr) (size : UInt64) : SolanaM Unit := do
  AccountView.requireNonDup acc GErr.aliased
  SolanaM.require (← AccountView.isWritable acc) Err.invalidAccountData
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr acc) progId) Err.illegalOwner
  SolanaM.require ((← AccountView.dataLen acc) == size) Err.invalidAccountData

-- LeanSVM/Verify/TypedMath.lean, lines 51–52, added upstream after Aura's compiler pin.
/-- Maximum of two `UInt64` values. -/
@[inline] def maxU64 (a b : UInt64) : UInt64 := if a >= b then a else b

/-- Strict coin-weighted majority `2 * yes > max(snapshot, live)`, evaluated as `yes > max / 2`
    so that no `u64` product can overflow. -/
@[inline] def strictMajority (yes snapshot live : UInt64) : Bool :=
  yes > maxU64 snapshot live / 2

/-- With both denominators set to the exact number of ballots cast, a strict
    majority means more votes than the opposing side, including the empty case. -/
theorem strictMajorityOfBallots (yes no total : UInt64)
    (exactTotal : total.toNat = yes.toNat + no.toNat) :
    strictMajority yes total total = true ↔ no.toNat < yes.toNat := by
  simp only [strictMajority, maxU64, ite_self, decide_eq_true_eq, gt_iff_lt,
    UInt64.lt_iff_toNat_lt, UInt64.toNat_div]
  have two : (2 : UInt64).toNat = 2 := rfl
  rw [two, exactTotal]
  omega

-- The caller bounds turnout at 32, including every subset tested below.
@[inline] def verdict (yes no : UInt64) : UInt64 :=
  let total := yes + no
  if strictMajority yes total total then 1
  else if strictMajority no total total then 2
  else 0

/-- Score one circle by removing all of its votes. Encode a participating
    circle as 8 and a changed verdict as 1, so four scores sum without carry. -/
@[noinline] def removalScore (pair : Ptr) (yes no result : UInt64) : SolanaM UInt64 := do
  let y ← loadU64 pair 0
  let n ← loadU64 pair 8
  if y == 0 && n == 0 then return 0
  SolanaM.require (y <= yes && n <= no) Err.invalidAccountData
  return if verdict (yes - y) (no - n) == result then 8 else 9

/-- Update a 112-byte poll inside the council account. The council authenticates
    the seat and enforces one ballot per proposal before calling this function.
    Circle indices are 1–4. Choices and verdicts use 1 for Yes and 2 for No. -/
@[noinline] def cast (poll : Ptr) (circle choice : UInt64) : SolanaM Unit := do
  SolanaM.require (1 <= circle && circle <= 4 && 1 <= choice && choice <= 2) Err.invalidInstructionData
  let side := poll + (choice - 1) * 8
  let group := side + circle * 16
  let previous ← loadU64 side 0
  let localCount ← loadU64 group 0
  SolanaM.require (localCount <= previous && previous < 32) Err.invalidAccountData
  storeU64 side 0 (previous + 1)
  storeU64 group 0 (localCount + 1)
  let yes ← loadU64 poll 0
  let no ← loadU64 poll 8
  let total ← checkedAdd64 yes no
  SolanaM.require (total <= 32) Err.invalidAccountData
  let result := verdict yes no
  let a ← removalScore (poll + 16) yes no result
  let b ← removalScore (poll + 32) yes no result
  let c ← removalScore (poll + 48) yes no result
  let d ← removalScore (poll + 64) yes no result
  let score := a + b + c + d
  storeU64 poll 80 result
  storeU64 poll 88 (score % 8)
  storeU64 poll 96 (score / 8)

end Foundra.PercolatorVote
