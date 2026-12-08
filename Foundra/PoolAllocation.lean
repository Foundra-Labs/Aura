import LeanSVM.Math
import LeanSVM.Verify.Specs

set_option warningAsError true

open LeanSVM LeanSVM.Verify

namespace Foundra.PoolAllocation

def cumulative (pot winningStake endpoint : Nat) : Nat :=
  pot * endpoint / winningStake

def intervalShare (pot winningStake start stop : Nat) : Nat :=
  cumulative pot winningStake stop - cumulative pot winningStake start

theorem cumulative_mono (pot winningStake : Nat) {start stop : Nat} (ordered : start ≤ stop) :
    cumulative pot winningStake start ≤ cumulative pot winningStake stop := by
  exact Nat.div_le_div_right (Nat.mul_le_mul_left pot ordered)

theorem adjacent_intervals_share (pot winningStake : Nat) {start middle stop : Nat}
    (first : start ≤ middle) (second : middle ≤ stop) :
    intervalShare pot winningStake start middle + intervalShare pot winningStake middle stop =
      intervalShare pot winningStake start stop := by
  have lower := cumulative_mono pot winningStake first
  have upper := cumulative_mono pot winningStake second
  unfold intervalShare
  omega

def distribute (pot winningStake start : Nat) : List Nat → Nat
  | [] => 0
  | weight :: rest =>
    intervalShare pot winningStake start (start + weight) +
      distribute pot winningStake (start + weight) rest

theorem distribution_eq_interval (pot winningStake start : Nat) (weights : List Nat) :
    distribute pot winningStake start weights = intervalShare pot winningStake start (start + weights.sum) := by
  induction weights generalizing start with
  | nil => simp [distribute, intervalShare]
  | cons weight rest ih =>
    simp only [distribute, ih, List.sum_cons]
    rw [adjacent_intervals_share pot winningStake (Nat.le_add_right start weight)
      (Nat.le_add_right (start + weight) rest.sum), Nat.add_assoc]

/-- Ordered shard weights, or all winning positions, consume the exact same pot. -/
theorem distribution_preserves_pot (pot : Nat) (weights : List Nat) (nonempty : 0 < weights.sum) :
    distribute pot weights.sum 0 weights = pot := by
  rw [distribution_eq_interval]
  simp [intervalShare, cumulative, Nat.mul_div_cancel pot nonempty]

@[inline] def quote (pot winningStake start stop : UInt64) : SolanaM UInt64 := do
  SolanaM.require (winningStake > 0 && start <= stop && stop <= winningStake) Err.invalidArgument
  let before ← Math.mulDiv64 pot start winningStake
  let after ← Math.mulDiv64 pot stop winningStake
  checkedSub64 after before Err.arithmeticOverflow

theorem quote_agrees_with_interval (pot winningStake start stop payout : UInt64) (s next : SvmState)
    (stack : 16 ≤ s.stackSp.toNat) (h : quote pot winningStake start stop s = .ok payout next) :
    payout.toNat = intervalShare pot.toNat winningStake.toNat start.toNat stop.toNat := by
  unfold quote at h
  simp only [bind_ok_iff, require_ok_iff] at h
  obtain ⟨_, gated, ⟨_, gateEq⟩, before, middle, hBefore, after, finish, hAfter, hSub⟩ := h
  subst gated
  have ⟨_, beforeExact, middleStack, _⟩ :=
    Math.mulDiv64_ok_spec pot start winningStake before s middle (by omega) hBefore
  have stackAvailable : 8 ≤ middle.stackSp.toNat := by
    rcases middleStack with same | shifted
    · rw [same]
      omega
    · have canSubtract : (8 : UInt64) ≤ s.stackSp := UInt64.le_iff_toNat_le.mpr (by
        change 8 ≤ s.stackSp.toNat
        omega)
      rw [shifted, UInt64.toNat_sub_of_le]
      · change 8 ≤ s.stackSp.toNat - 8
        omega
      · exact canSubtract
  have ⟨_, afterExact, _, _⟩ :=
    Math.mulDiv64_ok_spec pot stop winningStake after middle finish stackAvailable hAfter
  have ⟨_, _, payoutExact, _⟩ :=
    (checkedSub64_ok_iff after before Err.arithmeticOverflow payout finish next).mp hSub
  simp only [intervalShare, cumulative, payoutExact, beforeExact, afterExact]

-- Tests exercise the same arithmetic in compiled sBPF. This instruction holds no accounts or funds.
def quoteEntrypoint (input : Ptr) : SolanaM Unit := do
  let count ← Input.numAccounts input
  SolanaM.require (count == 0) Err.invalidArgument
  let (ix, _) ← Input.parse0 input
  SolanaM.require (ix.len == 32) Err.invalidInstructionData
  let pot ← loadU64 ix.ptr 0
  let winningStake ← loadU64 ix.ptr 8
  let start ← loadU64 ix.ptr 16
  let stop ← loadU64 ix.ptr 24
  let payout ← quote pot winningStake start stop
  let result ← stackAlloc 8
  storeU64 result 0 payout
  setReturnData result 8

end Foundra.PoolAllocation
