import Foundra.AuraIndependentMarket
import LeanSVM.Verify.Specs

set_option warningAsError true
open LeanSVM LeanSVM.Verify
namespace Foundra.AuraIndependentMarket

/-- Economic payout in unbounded integers. The reserve belongs to its
    depositor irrespective of the result. -/
def entitlement (status side y n reserve : UInt64) : Nat :=
  let yes := side == 0
  let pot := y.toNat + n.toNat
  let award := if status == DirectRange.paidYes then (if yes then pot else 0)
    else if status == DirectRange.paidNo then (if yes then 0 else pot)
    else if yes then y.toNat else n.toNat
  award + reserve.toNat

theorem refundExact (side y n reserve : UInt64) :
    entitlement AuraChallengeMarket.refundedDispute side y n reserve =
      (if side == 0 then y.toNat else n.toNat) + reserve.toNat := by
  simp [entitlement, AuraChallengeMarket.refundedDispute, DirectRange.paidYes, DirectRange.paidNo]

theorem reserveFloor (status side y n reserve : UInt64) :
    reserve.toNat ≤ entitlement status side y n reserve := Nat.le_add_left ..

theorem conserved (status y n reserve : UInt64) :
    entitlement status 0 y n reserve + entitlement status 1 y n reserve =
    (y.toNat + reserve.toNat) + (n.toNat + reserve.toNat) := by
  simp only [entitlement, beq_self_eq_true, show ((1 : UInt64) == 0) = false by decide,
    Bool.false_eq_true, ↓reduceIte]
  repeat' split
  all_goals omega

theorem creditExact {status side y n pot : UInt64} (sum : pot.toNat = y.toNat + n.toNat) :
    (credit status side y n pot).toNat =
      (entitlement status side y n 0) := by
  by_cases yes : (status == DirectRange.paidYes) = true
  · simp [credit, AuraChallengeMarket.credits, DirectRange.payoutPlan, entitlement,
      yes, IntervalEvidence.yes, sum, apply_ite UInt64.toNat]
  by_cases no : (status == DirectRange.paidNo) = true
  · simp [credit, AuraChallengeMarket.credits, DirectRange.payoutPlan, entitlement,
      yes, no, IntervalEvidence.yes, IntervalEvidence.no, sum, apply_ite UInt64.toNat]
  simp [credit, AuraChallengeMarket.credits, DirectRange.payoutPlan, entitlement, yes, no,
    IntervalEvidence.inconclusive, IntervalEvidence.yes, IntervalEvidence.no, apply_ite UInt64.toNat]

/-- The actual checked additions succeed even for the winner of a very
    asymmetric wager. No unsigned wrap or saturation is assumed. -/
theorem paymentExact (s : SvmState) (status side y n reserve : UInt64)
    (fits : y.toNat + n.toNat + 2 * reserve.toNat < 2^64) :
    ∃ value, payment status side y n reserve s = .ok value s ∧
      value.toNat = entitlement status side y n reserve := by
  have pot := checkedAdd64_succeeds y n s (by omega)
  have sum := ((checkedAdd64_ok_iff ..).mp pot).2.2.1
  let c := credit status side y n (y + n)
  have exactCredit : c.toNat + reserve.toNat = entitlement status side y n reserve := by
    rw [show c.toNat = _ from creditExact (status := status) (side := side) sum]
    simp only [entitlement, UInt64.toNat_zero, Nat.add_zero]
  have limit : entitlement status side y n reserve < 2^64 := by
    simp only [entitlement]
    repeat' split
    all_goals omega
  have gross := checkedAdd64_succeeds c reserve s (by omega)
  refine ⟨c + reserve, ?_, (((checkedAdd64_ok_iff ..).mp gross).2.2.1).trans exactCredit⟩
  simp only [payment, bind, SolanaM.bind, pot]
  exact gross

/-- Soundness of the on-chain check of the two signed rent amounts.
    This starts at the pair read from the Solana rent syscall. -/
theorem rentExact {s u post : SvmState} {deposit reserve rate factor : UInt64}
    (read : AuraChallengeMarket.readRentRate s = .ok (rate, factor) u)
    (ok : requireRent deposit reserve s = .ok () post) :
    deposit.toNat = 1080 * (rate.toNat * factor.toNat) ∧
    reserve.toNat = 128 * (rate.toNat * factor.toNat) := by
  simp only [requireRent, bind, SolanaM.bind, read] at ok
  change (do
    let unit ← checkedMul64 rate factor
    let storage ← checkedMul64 (recordSize + 128) unit
    let wallet ← checkedMul64 128 unit
    SolanaM.require (deposit == storage && reserve == wallet) Err.accountNotRentExempt :
      SolanaM Unit) u = .ok () post at ok
  simp only [bind_ok_iff, checkedMul64_ok_iff, require_ok_iff, Bool.and_eq_true, beq_iff_eq] at ok
  obtain ⟨_,_,⟨_,_,unit,_⟩, _,_,⟨_,_,storage,_⟩, _,_,⟨_,_,wallet,_⟩,⟨rfl,rfl⟩,_⟩ := ok
  rw [unit] at storage wallet
  exact ⟨storage,wallet⟩
end Foundra.AuraIndependentMarket
