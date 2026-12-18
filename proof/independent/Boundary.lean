import Example
import Truth
import OracleRule

/-! The evidence check is a reference policy. V5 does not enforce it.
    Derive the exact relationship between a passing reference check and
    V5's constructive payouts. A failed check is NOT a promise that V5
    would refuse the award. -/
set_option warningAsError true
open LeanSVM
namespace Foundra.AuraIndependentMarket.OracleRule
open Payment
variable {α : Type} [DecidableEq α] {s : SvmState} {rent : Svm.RentSysvar}
variable {first : UInt64} {rule : α → Option Bool} {xs : List (Evidence α)}

/-- Every reference-approved award corresponds to two directly constructed
    releases and to the unique rule-evaluated record. -/
theorem approvedSettlement (pending : Pending s rent) (order : first < 2)
    {b : Bool} (ok : checked s rule xs = code (some b)) :
    (∃ o, Sole xs o ∧ rule o.observation = some b) ∧
    SettlesAs s rent first (code (some b)) := by
  obtain ⟨eq,selected⟩ := checkedAgrees s rule xs b ok
  refine ⟨(resultIff rule xs b).mp selected,?_⟩
  rw [←eq]
  exact resolveDispute pending order

/-- This rule computes the reference credits using the actual stake fields.
    A missing, conflicting, ineligible or unsupported result returns both
    stakes and reserves. -/
def referenceCredit (s : SvmState) (rule : α → Option Bool)
    (xs : List (Evidence α)) (side : UInt64) : Nat :=
  award s (checked s rule xs) side

theorem referenceRefund (absent : ¬ ∃ o b, Sole xs o ∧ rule o.observation = some b ∧
    AuraChallengeMarket.ReviewQuorum Seal.data s (code (some b)) o.digest) (i : UInt64) :
    referenceCredit s rule xs i = claim s i := by
  rw [referenceCredit,(checkedRefundIff s rule xs).mpr absent,award,refundExact]
  rfl

theorem referenceConserved (s : SvmState) (rule : α → Option Bool)
    (xs : List (Evidence α)) :
    referenceCredit s rule xs 0 + referenceCredit s rule xs 1 =
      (s.readU64 (field DirectRange.yesStakeOffset)).toNat +
      (s.readU64 (field DirectRange.noStakeOffset)).toNat +
      2 * (s.readU64 (field reserveOffset)).toNat := by
  unfold referenceCredit award
  rw [conserved]
  omega

end Foundra.AuraIndependentMarket.OracleRule
