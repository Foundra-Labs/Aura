import Foundra.AuraFiveGuard
import Foundra.AuraFiveModel

/-! The fixed-width guard exactly computes the model on every event image.
    The count proof does not assume that rows contain valid classifications.
    The guard changes no memory or balances on either branch. -/
set_option warningAsError true
open LeanSVM
namespace Foundra.AuraFive
open AuraEnforce (mismatch triad)
open AuraObserveMarket (rows ruling word errors tallyExact)

variable {w : UInt64} {s t : SvmState} {event : AccountView} {u : Unit}

private def misses : List UInt64 → UInt64 → Nat
  | [], _ => 0
  | v :: r, k => (mismatch v k).toNat + misses r k

private theorem partition (r : List UInt64) (nonzero : w ≠ 0) :
    misses r w + r.count 0 + r.count w = r.length := by
  induction r with
  | nil => rfl
  | cons a r ih =>
    by_cases absent : a = 0
    · subst a
      simp [misses,mismatch,Ne.symm nonzero]
      omega
    by_cases agrees : a = w
    · subst a
      simp [misses,mismatch,nonzero]
      omega
    · simp [misses,mismatch,absent,agrees]
      omega

private theorem clearIff (r : List UInt64) :
    misses r w = 0 ↔ Model.clean r w = true := by
  induction r with
  | nil => exact iff_of_true rfl rfl
  | cons a r ih =>
    simp only [misses,Nat.add_eq_zero_iff,ih,Model.clean,List.all_cons,Bool.and_eq_true,mismatch]
    split <;> simp_all

private theorem exactWord (r : List UInt64) (short : r.length ≤ 9) (nz : w ≠ 0) :
    (UInt64.ofNat (misses r w)).toNat = misses r w := by
  have count := partition r nz
  rw [UInt64.toNat_ofNat',Nat.mod_eq_of_lt (by omega)]

private theorem triadWord (a b c : UInt64) :
    triad a b c w = UInt64.ofNat (misses [a,b,c] w) := by
  simp only [triad,misses,Nat.add_zero,UInt64.ofNat_add,UInt64.ofNat_toNat,UInt64.add_assoc]

private theorem triadClean (a b c : UInt64) (nz : w ≠ 0) :
    (triad a b c w == 0) = Model.clean [a,b,c] w := by
  apply Bool.eq_iff_iff.mpr
  rw [beq_iff_eq,triadWord,← UInt64.toNat_inj,exactWord _ (by simp) nz,
    UInt64.toNat_zero,clearIff]

private theorem total (a b c d e f g h i : UInt64) (nz : w ≠ 0) :
    decide (triad a b c w + triad d e f w + triad g h i w ≤ 5) =
      decide (errors [a,b,c,d,e,f,g,h,i] w ≤ 5) := by
  have packed : triad a b c w + triad d e f w + triad g h i w =
      UInt64.ofNat (misses [a,b,c,d,e,f,g,h,i] w) := by
    simp only [triad,misses,Nat.add_zero,UInt64.ofNat_add,UInt64.ofNat_toNat,UInt64.add_assoc]
  have count := partition [a,b,c,d,e,f,g,h,i] nz
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq,decide_eq_true_eq,packed,UInt64.le_iff_toNat_le,
    exactWord _ (by simp) nz,show (5:UInt64).toNat = 5 from rfl]
  unfold errors
  omega

theorem feasibleExact (s : SvmState) (event : AccountView) (nz : w ≠ 0) :
    feasible event w s = .ok (Model.compatible (rows s event) w) s := by
  simp only [feasible,AccountView.readDataU64,rawLoadU64,bind,SolanaM.bind,pure,SolanaM.pure,
    total _ _ _ _ _ _ _ _ _ nz, triadClean _ _ _ nz]
  rfl

theorem guardStep (s : SvmState) (event : AccountView) :
    guard event s = if Model.accepted (rows s event) then .ok () s else .err Err.invalidAccountData s := by
  simp only [guard,bind,SolanaM.bind,tallyExact,
    feasibleExact s event (w := DirectRange.paidYes) (by decide),
    feasibleExact s event (w := DirectRange.paidNo) (by decide),
    feasibleExact s event (w := AuraChallengeMarket.refundedDispute) (by decide)]
  change SolanaM.require (Model.accepted (rows s event)) Err.invalidAccountData s = _
  cases Model.accepted (rows s event) <;> rfl

theorem guardIff :
    guard event s = .ok u t ↔ Model.accepted (rows s event) = true ∧ t = s := by
  rw [guardStep]
  cases u
  cases Model.accepted (rows s event) <;> simp [eq_comm]

theorem guardReject (bad : Model.accepted (rows s event) = false) :
    guard event s = .err Err.invalidAccountData s := by
  rw [guardStep,bad]
  rfl

end Foundra.AuraFive
