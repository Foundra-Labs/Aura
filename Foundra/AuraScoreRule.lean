import Foundra.AuraIndependentMarket

/-! A binary prediction on the strict ordering of two official scores.
    Unanimous raw scores, a common evidence digest and a matching candidate
    verdict are all required before an award. Otherwise both stakes return. -/
set_option warningAsError true
namespace Foundra.AuraScoreRule
open DirectRange (paidYes paidNo)
open AuraChallengeMarket (refundedDispute)

@[inline] def decideScore (candidate sameDigest fa a b fb c d fc e f : UInt64) : UInt64 :=
  if sameDigest == 1 && fa == 1 && fb == 1 && fc == 1 &&
      a == c && b == d && a == e && b == f then
    if candidate == paidYes && b < a then paidYes
    else if candidate == paidNo && a < b then paidNo
    else refundedDispute
  else refundedDispute

/-- All reports present, agreeing on both raw numbers in order. -/
def Agreed (sameDigest fa a b fb c d fc e f : UInt64) : Prop :=
  sameDigest = 1 ∧ fa = 1 ∧ fb = 1 ∧ fc = 1 ∧
  a = c ∧ b = d ∧ a = e ∧ b = f

/-- Ties have no decisive ruling. -/
def Correct (verdict x y : UInt64) : Prop :=
  (verdict = paidYes ∧ y < x) ∨ (verdict = paidNo ∧ x < y)

variable {candidate sameDigest fa a b fb c d fc e f x y : UInt64}

private theorem rule :
    decideScore candidate sameDigest fa a b fb c d fc e f =
      if sameDigest = 1 ∧ fa = 1 ∧ fb = 1 ∧ fc = 1 ∧ a = c ∧ b = d ∧ a = e ∧ b = f then
        if candidate = paidYes ∧ b < a then paidYes
        else if candidate = paidNo ∧ a < b then paidNo else refundedDispute
      else refundedDispute := by
  simp only [decideScore,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,and_assoc]

theorem yesIff :
    decideScore candidate sameDigest fa a b fb c d fc e f = paidYes ↔
    Agreed sameDigest fa a b fb c d fc e f ∧ (candidate = paidYes ∧ b < a) := by
  rw [rule]
  unfold Agreed
  unfold paidYes paidNo refundedDispute
  repeat' split
  all_goals grind

theorem noIff :
    decideScore candidate sameDigest fa a b fb c d fc e f = paidNo ↔
    Agreed sameDigest fa a b fb c d fc e f ∧ (candidate = paidNo ∧ a < b) := by
  rw [rule]
  unfold Agreed
  unfold paidYes paidNo refundedDispute
  repeat' split
  all_goals grind

theorem refundIff :
    decideScore candidate sameDigest fa a b fb c d fc e f = refundedDispute ↔
    ¬ (Agreed sameDigest fa a b fb c d fc e f ∧ Correct candidate a b) := by
  rw [rule]
  unfold Agreed Correct
  unfold paidYes paidNo refundedDispute
  repeat' split
  all_goals grind

theorem exactDecision :
    decideScore candidate sameDigest fa a b fb c d fc e f = refundedDispute ∨
    (Agreed sameDigest fa a b fb c d fc e f ∧ Correct candidate a b ∧
      decideScore candidate sameDigest fa a b fb c d fc e f = candidate) := by
  by_cases h : Agreed sameDigest fa a b fb c d fc e f ∧ Correct candidate a b
  · refine .inr ⟨h.1,h.2,?_⟩
    rcases h.2 with yes | no
    · exact (yesIff.mpr ⟨h.1,yes⟩).trans yes.1.symm
    · exact (noIff.mpr ⟨h.1,no⟩).trans no.1.symm
  · exact .inl (refundIff.mpr h)

/-- An honest source either withholds a complete report or supplies the
    true ordered pair. The official scores and the source authentication
    are external facts, never inferred here from a digest or a flag. -/
def Honest (flag u v x y : UInt64) : Prop :=
  flag ≠ 1 ∨ (u = x ∧ v = y)

def OneHonest (fa a b fb c d fc e f x y : UInt64) : Prop :=
  Honest fa a b x y ∨ Honest fb c d x y ∨ Honest fc e f x y

theorem Agreed.truth (agree : Agreed sameDigest fa a b fb c d fc e f)
    (honest : OneHonest fa a b fb c d fc e f x y) : a = x ∧ b = y := by
  obtain ⟨_,p,q,r,ac,bd,ae,bf⟩ := agree
  rcases honest with one | two | three
  · exact one.resolve_left (fun h => h p)
  · obtain ⟨cx,dy⟩ := two.resolve_left (fun h => h q)
    exact ⟨ac.trans cx,bd.trans dy⟩
  · obtain ⟨ex,fy⟩ := three.resolve_left (fun h => h r)
    exact ⟨ae.trans ex,bf.trans fy⟩

theorem noWrongAward (honest : OneHonest fa a b fb c d fc e f x y)
    (paid : decideScore candidate sameDigest fa a b fb c d fc e f ≠ refundedDispute) :
    decideScore candidate sameDigest fa a b fb c d fc e f = candidate ∧
    Correct candidate x y := by
  obtain ⟨agree,right,chosen⟩ := exactDecision.resolve_left paid
  obtain ⟨ax,by'⟩ := agree.truth honest
  exact ⟨chosen,by rwa [ax,by'] at right⟩

theorem correctCandidatePays (right : Correct candidate x y) :
    decideScore candidate 1 1 x y 1 x y 1 x y = candidate := by
  have agree : Agreed 1 1 x y 1 x y 1 x y := by simp [Agreed]
  rcases right with yes | no
  · exact (yesIff.mpr ⟨agree,yes⟩).trans yes.1.symm
  · exact (noIff.mpr ⟨agree,no⟩).trans no.1.symm

theorem tieRefund (honest : OneHonest fa a b fb c d fc e f x x) :
    decideScore candidate sameDigest fa a b fb c d fc e f = refundedDispute := by
  apply refundIff.mpr
  rintro ⟨agree,correct⟩
  obtain ⟨ax,bx⟩ := agree.truth honest
  simp [Correct,ax,bx] at correct

/-- Any refused decision preserves each original stake, independently
    of how the caller represents the combined pot. -/
theorem fallbackCredits (yesStake noStake pot : UInt64)
    (refused : ¬ (Agreed sameDigest fa a b fb c d fc e f ∧ Correct candidate a b)) :
    AuraChallengeMarket.credits
      (decideScore candidate sameDigest fa a b fb c d fc e f) yesStake noStake pot =
        (yesStake,noStake) := by
  rw [refundIff.mpr refused]
  exact AuraChallengeMarket.unresolvedReturnsOriginalStakes _ _ _

/-- These credits describe the stake component of the payout. The
    arithmetic premise is exact in natural numbers, excluding overflow. -/
theorem correctCredits {yesStake noStake pot : UInt64}
    (sum : pot.toNat = yesStake.toNat + noStake.toNat)
    (right : Correct candidate x y) :
    (AuraChallengeMarket.credits candidate yesStake noStake pot).1.toNat =
      (if y < x then yesStake.toNat + noStake.toNat else 0) ∧
    (AuraChallengeMarket.credits candidate yesStake noStake pot).2.toNat =
      (if x < y then yesStake.toNat + noStake.toNat else 0) := by
  rcases right with ⟨rfl,yes⟩ | ⟨rfl,no⟩
  · have nx : ¬ x < y := UInt64.not_lt.mpr (UInt64.le_of_lt yes)
    simp [AuraChallengeMarket.credits,DirectRange.payoutPlan,IntervalEvidence.yes,
      paidYes,yes,nx,sum]
  · have ny : ¬ y < x := UInt64.not_lt.mpr (UInt64.le_of_lt no)
    simp [AuraChallengeMarket.credits,DirectRange.payoutPlan,IntervalEvidence.yes,
      IntervalEvidence.no,paidYes,paidNo,no,ny,sum]

/-- One honest source precludes any pot transfer to the wrong side.
    Every other case returns the two stakes. -/
theorem safeCredits {yesStake noStake pot : UInt64}
    (sum : pot.toNat = yesStake.toNat + noStake.toNat)
    (honest : OneHonest fa a b fb c d fc e f x y) :
    let status := decideScore candidate sameDigest fa a b fb c d fc e f
    let pay := AuraChallengeMarket.credits status yesStake noStake pot
    (status = refundedDispute ∧ pay = (yesStake,noStake)) ∨
    (Correct status x y ∧
      pay.1.toNat = (if y < x then yesStake.toNat + noStake.toNat else 0) ∧
      pay.2.toNat = (if x < y then yesStake.toNat + noStake.toNat else 0)) := by
  dsimp only
  by_cases refused : decideScore candidate sameDigest fa a b fb c d fc e f = refundedDispute
  · exact .inl ⟨refused,fallbackCredits _ _ _ (refundIff.mp refused)⟩
  · obtain ⟨chosen,right⟩ := noWrongAward honest refused
    rw [chosen]
    exact .inr ⟨right,correctCredits sum right⟩

end Foundra.AuraScoreRule
