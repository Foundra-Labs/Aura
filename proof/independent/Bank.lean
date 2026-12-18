import Foundra.AuraIndependentSettlement
import Svm.Spec.Txn.RentState

/-! The release reaches Solana's rent-exemption floor. This connects the
    source balance theorem to the pinned runtime's actual rent predicate.
    No assumptions about the other bettor's account are required. -/
set_option warningAsError true
open LeanSVM
namespace Foundra.AuraIndependentMarket
open Svm (rentExemptMinimum staticRentTransitionAllowed)

theorem rentQuoteMatches {s u post : SvmState} {deposit reserve rate factor : UInt64}
    {rent : Svm.RentSysvar}
    (read : AuraChallengeMarket.readRentRate s = .ok (rate, factor) u)
    (ok : requireRent deposit reserve s = .ok () post)
    (bankRate : rent.lamportsPerByteYear = rate.toNat)
    (threshold : (rent.exemptionThresholdBits = 0x3ff0000000000000 ∧ factor = 1) ∨
      (rent.exemptionThresholdBits = 0x4000000000000000 ∧ factor = 2)) :
    deposit.toNat = rentExemptMinimum rent recordSize.toNat ∧
    reserve.toNat = rentExemptMinimum rent 0 := by
  obtain ⟨d,w⟩ := rentExact read ok
  rcases threshold with ⟨bits,rfl⟩ | ⟨bits,rfl⟩
  · simp only [UInt64.toNat_one, Nat.mul_one] at d w
    simp only [rentExemptMinimum, bits, bankRate, beq_self_eq_true, ↓reduceIte,
      Svm.accountStorageOverhead, show recordSize.toNat = 952 by decide]
    constructor
    · change deposit.toNat = (1080 * rate.toNat) % 2^64
      rw [← d,Nat.mod_eq_of_lt (UInt64.toNat_lt _)]
    · change reserve.toNat = (128 * rate.toNat) % 2^64
      rw [← w,Nat.mod_eq_of_lt (UInt64.toNat_lt _)]
  · simp only [rentExemptMinimum, bits, bankRate, beq_self_eq_true, ↓reduceIte,
      show ((0x4000000000000000 : Nat) == 0x3ff0000000000000) = false by decide,
      Bool.false_eq_true, Svm.accountStorageOverhead, show recordSize.toNat = 952 by decide]
    simp only [show (2 : UInt64).toNat = 2 by decide] at d w
    have d' : 2160 * rate.toNat = deposit.toNat := by omega
    have w' : 256 * rate.toNat = reserve.toNat := by omega
    constructor
    · change deposit.toNat = (2160 * rate.toNat) % 2^64
      rw [d',Nat.mod_eq_of_lt (UInt64.toNat_lt _)]
    · change reserve.toNat = (256 * rate.toNat) % 2^64
      rw [w',Nat.mod_eq_of_lt (UInt64.toNat_lt _)]

/-- The V4 failure condition for a positive payment into an empty wallet,
    including under relaxed rent rules. -/
theorem belowMinimumRejected (rent : Svm.RentSysvar) (amount : Nat)
    (positive : 0 < amount) (low : amount < rentExemptMinimum rent 0) (relax : Bool) :
    staticRentTransitionAllowed rent 0 amount 0 relax = false := by
  simp [staticRentTransitionAllowed, Svm.preRentState, Svm.postRentState, Svm.rentState,
    Svm.rentTransitionAllowed, Nat.ne_of_gt positive, Nat.not_le.mpr low]

theorem coveredTransition (rent : Svm.RentSysvar) (before after size : Nat)
    (covered : rentExemptMinimum rent size ≤ after) (relax : Bool) :
    staticRentTransitionAllowed rent before after size relax = true := by
  unfold staticRentTransitionAllowed Svm.postRentState
  simp only [Nat.not_lt.mpr covered, decide_false, Bool.and_false, Bool.false_and, Bool.false_eq_true,
    ↓reduceIte, Svm.rentState, ge_iff_le, covered]
  split <;> rfl

namespace Payment
/-- Even when a recipient starts at zero, the source pays the full
    entitlement, both rent checks pass, and the other side remains funded.
    The schedule need not be identical if the reserved amounts still cover it. -/
theorem rentSafeRelease {s : SvmState} {program : Ptr} {side : UInt64} (rent : Svm.RentSysvar)
    (ready : Eligible s program side) (bounded : fits s)
    (funded : solvent s (rentExemptMinimum rent recordSize.toNat))
    (covered : rentExemptMinimum rent 0 ≤ (s.readU64 (field reserveOffset)).toNat)
    (empty : s.readU64 (balance wallet) = 0) :
    ∃ post amount, release record wallet program side s = .ok () post ∧
      Paid s post (releasedOffset side) (releasedOffset (1-side)) amount ∧
      (post.readU64 (balance wallet)).toNat = gross s side ∧
      solvent post (rentExemptMinimum rent recordSize.toNat) ∧ fits post ∧
      due post side = 0 ∧ due post (1-side) = due s (1-side) ∧
      ∀ relax : Bool,
        staticRentTransitionAllowed rent 0 (post.readU64 (balance wallet)).toNat 0 relax = true ∧
        staticRentTransitionAllowed rent (s.readU64 (balance record)).toNat
          (post.readU64 (balance record)).toNat recordSize.toNat relax = true := by
  obtain ⟨post,amount,ok,paid,exactCredit,solvent',fits',settled,intact⟩ :=
    emptyDelivery ready bounded funded empty
  refine ⟨post,amount,ok,paid,exactCredit,solvent',fits',settled,intact,fun relax => ⟨?_,?_⟩⟩
  · apply coveredTransition
    rw [exactCredit]
    exact Nat.le_trans covered (reserveFloor _ _ _ _ _)
  · apply coveredTransition
    unfold solvent at solvent'
    omega

/-- A correctly addressed dispute refund from the wire entrypoint pays the
    original stake plus its reserve to an empty account. The counterparty is
    absent from this instruction and keeps its full remaining claim. -/
theorem refundToEmpty {s : SvmState} {side : UInt64} (rent : Svm.RentSysvar)
    (wire : Wire s side) (ready : Eligible s programAddr side)
    (refund : s.readU64 (field 0) = AuraChallengeMarket.refundedDispute)
    (bounded : fits s) (funded : solvent s (rentExemptMinimum rent recordSize.toNat))
    (covered : rentExemptMinimum rent 0 ≤ (s.readU64 (field reserveOffset)).toNat)
    (empty : s.readU64 (balance wallet) = 0) :
    ∃ post, entrypoint Seal.input s = .ok () post ∧
      (post.readU64 (balance wallet)).toNat =
       (if side == 0 then (s.readU64 (field DirectRange.yesStakeOffset)).toNat else
        (s.readU64 (field DirectRange.noStakeOffset)).toNat) + (s.readU64 (field reserveOffset)).toNat ∧
      due post side = 0 ∧ due post (1-side) = due s (1-side) ∧
      solvent post (rentExemptMinimum rent recordSize.toNat) ∧
      ∀ relax : Bool, staticRentTransitionAllowed rent 0 (post.readU64 (balance wallet)).toNat 0 relax = true ∧
        staticRentTransitionAllowed rent (s.readU64 (balance record)).toNat
          (post.readU64 (balance record)).toNat recordSize.toNat relax = true := by
  obtain ⟨post,_,ok,_,credit,keep,_,used,other,allowed⟩ := rentSafeRelease rent ready bounded funded covered empty
  rw [wire.entry]
  refine ⟨post,ok,?_,used,other,keep,allowed⟩
  rw [credit,gross,refund,refundExact]

end Payment
end Foundra.AuraIndependentMarket
