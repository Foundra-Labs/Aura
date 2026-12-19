import Foundra.AuraProvenanceWitness

/-! Advisory stress test on authenticated rows. Each listed scenario
    contains the keys one common cause could mislead. We consider the
    union of the three-error model and all listed scenarios. Combined
    failures must be included explicitly. No hidden origin is inferred. -/
set_option warningAsError true
set_option maxHeartbeats 600000
namespace Foundra.AuraProvenance.Audit
open AuraProvenanceIndependence
open AuraObserveMarket (outcome resolve errors)
open DirectRange (paidYes paidNo)
open AuraChallengeMarket (refundedDispute)

abbrev Scenarios := List (List Nat)

def Compatible (xs : List Seat) (f : Seat → UInt64) (risks : Scenarios) (w : UInt64) : Prop :=
  outcome w ∧ (errors (xs.map f) w ≤ 3 ∨ ∃ d ∈ risks, Permitted xs d w f)

def candidates (xs : List Seat) (f : Seat → UInt64) (risks : Scenarios) : List UInt64 :=
  [paidYes,paidNo,refundedDispute].filter fun w =>
    decide (errors (xs.map f) w ≤ 3) ||
      risks.any fun d => xs.all fun s => both d s || f s == 0 || f s == w

def approve (xs : List Seat) (f : Seat → UInt64) (risks : Scenarios) (w : UInt64) : Bool :=
  let choices := candidates xs f risks
  resolve (xs.map f) == w && choices.contains w && choices.all fun t => t == w

variable {xs : List Seat} {f : Seat → UInt64} {risks : Scenarios} {w t : UInt64}
    {p : Seat → Report} {bad : List Nat} {signed : Nat → Seat → Report → Prop}

private theorem allowed {d : List Nat} :
    (xs.all fun s => both d s || f s == 0 || f s == w) = true ↔ Permitted xs d w f := by
  simp only [List.all_eq_true, Bool.or_eq_true, beq_iff_eq, Permitted]
  constructor
  · intro h s hs healthy
    have a := h s hs
    simp [healthy] at a
    exact a
  · intro h s hs
    cases a : both d s
    · simpa using h s hs a
    · simp

theorem candidatesIff :
    w ∈ candidates xs f risks ↔ Compatible xs f risks w := by
  simp only [candidates,List.mem_filter,List.mem_cons,List.not_mem_nil,or_false,
    Bool.or_eq_true,decide_eq_true_eq,List.any_eq_true,allowed,Compatible,outcome]

/-- Require at least one explanation. Contradictory data cannot earn
    approval simply because there is no compatible world. -/
theorem approveIff :
    approve xs f risks w = true ↔
      resolve (xs.map f) = w ∧ Compatible xs f risks w ∧
      ∀ t, Compatible xs f risks t → t = w := by
  simp only [approve,Bool.and_eq_true,beq_iff_eq,List.contains_iff_mem,
    List.all_eq_true,candidatesIff,and_assoc]

theorem covered (auth : Paired xs p signed) (sound : Direct bad t signed)
    (real : outcome t)
    (cover : (vulnerable xs bad).length ≤ 3 ∨ ∃ d ∈ risks, bad ⊆ d) :
    Compatible xs (fun s => (p s).value) risks t := by
  have ok := dualControl auth sound
  refine ⟨real,?_⟩
  rcases cover with limit | ⟨d,member,sub⟩
  · exact .inl (Nat.le_trans (errorBound ok) limit)
  · refine .inr ⟨d,member,?_⟩
    intro s hs clear
    apply ok s hs
    cases fail : both bad s with
    | false => rfl
    | true =>
      have pair := of_decide_eq_true fail
      have bothD : both d s = true := decide_eq_true ⟨sub pair.1, sub pair.2⟩
      exact (Bool.false_ne_true (clear.symm.trans bothD)).elim

theorem soundWhenCovered (auth : Paired xs p signed) (sound : Direct bad t signed)
    (real : outcome t)
    (cover : (vulnerable xs bad).length ≤ 3 ∨ ∃ d ∈ risks, bad ⊆ d)
    (ok : approve xs (fun s => (p s).value) risks w = true) : w = t :=
  ((approveIff.mp ok).2.2 _ (covered auth sound real cover)).symm

theorem ambiguous (a : w ∈ candidates xs f risks) (b : t ∈ candidates xs f risks)
    (diff : w ≠ t) :
    ¬ ∃ result, ∀ u, Compatible xs f risks u → u = result := by
  rintro ⟨result,h⟩
  exact diff ((h _ (candidatesIff.mp a)).trans (h _ (candidatesIff.mp b)).symm)

/-- If the same hidden source could mislead every signer, public
    reports alone cannot rule out any legitimate outcome. -/
theorem allExposed (full : keys xs ∈ risks) :
    w ∈ candidates xs f risks ↔ outcome w := by
  rw [candidatesIff]
  refine ⟨fun h => h.1,fun valid => ⟨valid,.inr ⟨keys xs,full,?_⟩⟩⟩
  intro s hs clear
  have hit : both (keys xs) s = true := by
    apply decide_eq_true
    exact ⟨List.mem_append_left _ (List.mem_map_of_mem hs),
      List.mem_append_right _ (List.mem_map_of_mem hs)⟩
  exact (Bool.false_ne_true (clear.symm.trans hit)).elim

open Witness (seats reading)
def captured (s : Seat) : UInt64 := (reading s).value

-- The reproducer matches the first four seats and both vectors to the
-- batch results and the public common-frame grouping.
def common : Scenarios := [keys (seats.take 4)]
def shared (s : Seat) : UInt64 :=
  if (seats.take 4).any (fun a => a.wallet == s.wallet) then paidNo else captured s

theorem lateAccepted :
    seats.map captured = [3,3,3,2,2,2,2,0,0] ∧
    candidates seats captured [] = [paidYes] ∧ approve seats captured [] paidYes = true := by
  decide

theorem sharedRejected :
    seats.map shared = [3,3,3,3,2,2,2,0,0] ∧
    resolve (seats.map shared) = paidNo ∧
    approve seats shared [] paidNo = true ∧
    candidates seats shared common = [paidYes,paidNo] ∧
    approve seats shared common paidNo = false := by
  decide

theorem sharedAmbiguous :
    ¬ ∃ result, ∀ u, Compatible seats shared common u → u = result := by
  have both := sharedRejected.2.2.2.1
  exact ambiguous (w := paidYes) (t := paidNo) (by rw [both]; simp) (by rw [both]; simp) (by decide)

end Foundra.AuraProvenance.Audit
