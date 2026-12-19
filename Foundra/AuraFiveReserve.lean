import Foundra.AuraObserveLimit

/-! A separate information bound for possible future reserve observers.

    There are three ordered triads and r precommitted additional positions.
    Every position may abstain. Either at most five positions anywhere give
    a false result, or all false reports lie in two primary triads and every
    responding reserve is correct. The latter case protects against six
    errors. It cannot be stacked with more errors in the reserves.

    This file describes an extended roster. The nine-seat V11 program
    does not create additional positions or assume these reports arrive. -/
set_option warningAsError true
namespace Foundra.AuraFive.Reserve

/-- Ordered reports. Zero denotes absence, 2 Yes, 3 No, 6 tie.
    Other nonzero codes count against every candidate. -/
structure View where
  a : List UInt64
  b : List UInt64
  c : List UInt64
  extra : List UInt64

def reports (v : View) := v.a ++ v.b ++ v.c ++ v.extra

def Shape (v : View) (r : Nat) :=
  v.a.length = 3 ∧ v.b.length = 3 ∧ v.c.length = 3 ∧ v.extra.length = r

def outcome (w : UInt64) : Prop := w = 2 ∨ w = 3 ∨ w = 6

def wrong (xs : List UInt64) (w : UInt64) : Nat :=
  xs.countP fun x => x != 0 && x != w

def fits (v : View) (w : UInt64) : Bool :=
  decide (wrong (reports v) w ≤ 5 ∨
    wrong v.extra w = 0 ∧ (wrong v.a w = 0 ∨ wrong v.b w = 0 ∨ wrong v.c w = 0))

/-- An admissible hidden world. Reserve count r and absence allowance e
    are fixed before any observations. -/
def Possible (r e : Nat) (v : View) (w : UInt64) : Prop :=
  Shape v r ∧ (reports v).count 0 ≤ e ∧ outcome w ∧ fits v w = true

/-- A total-correctness requirement. A wait or refund cannot meet it
    when the actual classification is a decisive result. -/
def Correct (r e : Nat) (rule : View → UInt64) : Prop :=
  ∀ v w, Possible r e v w → rule v = w

/-- An executable reference decoder. Zero means the evidence is
    inconclusive. No caller can supply the classification to return. -/
def resolve (v : View) : UInt64 :=
  if fits v 2 && !fits v 3 && !fits v 6 then 2
  else if fits v 3 && !fits v 2 && !fits v 6 then 3
  else if fits v 6 && !fits v 2 && !fits v 3 then 6
  else 0

variable {v : View} {w t : UInt64} {r e : Nat}

private theorem disjoint (xs : List UInt64) (ne : w ≠ t) :
    xs.length ≤ xs.count 0 + wrong xs w + wrong xs t := by
  unfold wrong
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.length_cons,List.count_cons,List.countP_cons,Bool.and_eq_true,
      bne_iff_ne,beq_iff_eq]
    split <;> split <;> split <;> grind

private theorem six (shape : Shape v r)
    (good : fits v t = true) : wrong (reports v) t ≤ 6 := by
  simp only [fits,decide_eq_true_eq] at good
  rcases good with cap | ⟨reserve,one⟩
  · omega
  have cap (xs : List UInt64) : wrong xs t ≤ xs.length := List.countP_le_length
  have a := cap v.a
  have b := cap v.b
  have c := cap v.c
  unfold Shape at shape
  have sum : wrong (reports v) t =
      wrong v.a t + wrong v.b t + wrong v.c t + wrong v.extra t := by
    simp only [reports,wrong,List.countP_append]
  rcases one with h | h | h <;> omega

/-- At least twelve actual reports preclude distinct compatible results.
    If one world has at most five errors, the two worlds have at most
    eleven between them. If both have six, every responding reserve is
    correct in both worlds and some reserve must have responded. -/
theorem unique (shape : Shape v r) (enough : 12 + (reports v).count 0 ≤ (reports v).length)
    (first : fits v w = true) (second : fits v t = true) : w = t := by
  by_cases eq : w = t
  · exact eq
  have all := disjoint (reports v) eq
  have left := six shape first
  have right := six shape second
  have reserve (k : UInt64) (h : fits v k = true) (limit : 5 < wrong (reports v) k) :
      wrong v.extra k = 0 := by
    simp only [fits,decide_eq_true_eq] at h
    exact (h.resolve_left (by omega)).1
  have lw := reserve w first (by omega)
  have rt := reserve t second (by omega)
  have split := disjoint v.extra eq
  have absent : v.extra.count 0 ≤ (reports v).count 0 := by
    simp only [reports,List.count_append]
    omega
  have len : (reports v).length = 9 + v.extra.length := by
    simp only [reports,List.length_append,shape.1,shape.2.1,shape.2.2.1]
  omega

/-- Safety holds even before the last required report arrives. -/
theorem safe (real : outcome w) (good : fits v w = true) (done : resolve v ≠ 0) :
    resolve v = w := by
  unfold resolve at *
  rcases real with rfl | rfl | rfl <;> simp [good] at * <;> exact done

theorem sufficient (room : 3 + e ≤ r) : Correct r e resolve := by
  rintro v w ⟨shape,absent,real,good⟩
  have len : (reports v).length = 9 + r := by
    simp only [reports,List.length_append,shape.1,shape.2.1,shape.2.2.1,shape.2.2.2]
  have enough : 12 + (reports v).count 0 ≤ (reports v).length := by omega
  have only (k : UInt64) (ne : w ≠ k) : fits v k = false := by
    cases h : fits v k
    · rfl
    · exact (ne (unique shape enough good h)).elim
  rcases real with rfl | rfl | rfl
  · simp [resolve, good, only 3 (by decide), only 6 (by decide)]
  · simp [resolve, good, only 2 (by decide), only 6 (by decide)]
  · simp [resolve, good, only 2 (by decide), only 3 (by decide)]

/-- Six Yes reports from the first two groups, three No reports from
    the other group and up to two further No reports from reserves. -/
def splitView (r : Nat) : View :=
  ⟨[2,2,2], [2,2,2], [3,3,3],
    List.replicate (min r 2) 3 ++ List.replicate (r - 2) 0⟩

theorem ambiguity (short : r < 3 + e) :
    Possible r e (splitView r) 2 ∧ Possible r e (splitView r) 3 := by
  simp [Possible,Shape,outcome,fits,reports,wrong,splitView,List.count_replicate,
    List.countP_replicate]
  <;> omega

theorem impossible (short : r < 3 + e) (rule : View → UInt64) :
    ¬ Correct r e rule := by
  intro total
  have both := ambiguity short
  have eq := (total _ _ both.1).symm.trans (total _ _ both.2)
  contradiction

theorem solvableIff : (∃ rule, Correct r e rule) ↔ 3 + e ≤ r := by
  constructor
  · rintro ⟨rule,total⟩
    exact Nat.le_of_not_gt fun short => impossible short rule total
  · exact fun room => ⟨_,sufficient room⟩

theorem fullReports : (∃ rule, Correct r 0 rule) ↔ 3 ≤ r := by
  simpa using (solvableIff (r := r) (e := 0))

/-- Under only the five-fault assumption, the standard two-way lower
    bound is one observer smaller. -/
theorem fiveOnly : (∃ rule, AuraObserveLimit.Correct (9+r) 5 e rule) ↔ 2 + e ≤ r := by
  rw [AuraObserveLimit.solvableIff]
  omega

/-- The target incident. Exactly five primary reports are wrong, with
    at least one in each triad. This is a property of the hidden world,
    never an input to the decision procedure. -/
def Across (v : View) (w : UInt64) : Prop :=
  wrong v.a w + wrong v.b w + wrong v.c w = 5 ∧
  0 < wrong v.a w ∧ 0 < wrong v.b w ∧ 0 < wrong v.c w

/-- Safety is required for *every* admissible world. A decision is
    required for the five-across-three incident, even with e absences. -/
def Protects (r e : Nat) (rule : View → UInt64) : Prop :=
  ∀ v w, Possible r e v w → (rule v ≠ 0 ∨ Across v w) → rule v = w

/-- Eleven responses suffice for this incident. All five possible
    errors have already occurred in the primary roster. When testing a
    rival answer, six disagreements are unavoidable and at least one
    disagreement is on a reserve, ruling out both failure scenarios. -/
theorem early (shape : Shape v r) (enough : 11 + (reports v).count 0 ≤ (reports v).length)
    (real : outcome w) (good : fits v w = true) (across : Across v w) : resolve v = w := by
  have sum : wrong (reports v) w =
      wrong v.a w + wrong v.b w + wrong v.c w + wrong v.extra w := by
    simp only [reports,wrong,List.countP_append]
  have cap : wrong (reports v) w ≤ 5 := by
    simp only [fits,decide_eq_true_eq] at good
    unfold Across at across
    omega
  have extra : wrong v.extra w = 0 := by have := across.1; omega
  have absent : v.extra.count 0 ≤ (reports v).count 0 := by
    simp only [reports,List.count_append]
    omega
  have len : (reports v).length = 9 + v.extra.length := by
    simp only [reports,List.length_append,shape.1,shape.2.1,shape.2.2.1]
  have only (k : UInt64) (ne : w ≠ k) : fits v k = false := by
    have := disjoint (reports v) ne
    have other := disjoint v.extra ne
    simp only [fits,decide_eq_false_iff_not]
    omega
  rcases real with rfl | rfl | rfl
  · simp [resolve, good, only 3 (by decide), only 6 (by decide)]
  · simp [resolve, good, only 2 (by decide), only 6 (by decide)]
  · simp [resolve, good, only 2 (by decide), only 3 (by decide)]

theorem earlySufficient (room : 2 + e ≤ r) : Protects r e resolve := by
  rintro v w ⟨shape,absent,real,good⟩ (done|target)
  · exact safe real good done
  have len : (reports v).length = 9 + r := by
    simp only [reports,List.length_append,shape.1,shape.2.1,shape.2.2.1,shape.2.2.2]
  exact early shape (by omega) real good target

def tenView (r : Nat) : View :=
  ⟨[3,3,2],[2,3,3],[3,2,2],
    List.replicate (min r 1) 2 ++ List.replicate (r - 1) 0⟩

theorem tenAmbiguous (short : r < 2 + e) :
    Possible r e (tenView r) 2 ∧ Across (tenView r) 2 ∧ Possible r e (tenView r) 3 := by
  simp [Possible,Shape,outcome,fits,reports,wrong,Across,tenView,List.count_replicate,
    List.countP_replicate]
  <;> omega

theorem earlyIff : (∃ rule, Protects r e rule) ↔ 2 + e ≤ r := by
  constructor
  · rintro ⟨rule,works⟩
    apply Nat.le_of_not_gt
    intro short
    obtain ⟨yes,across,no⟩ := tenAmbiguous short
    have pay := works _ _ yes (.inr across)
    have opposite := works _ _ no (.inl (by rw [pay]; decide))
    exact (show (2 : UInt64) ≠ 3 by decide) (pay.symm.trans opposite)
  · exact fun room => ⟨_,earlySufficient room⟩

theorem targetExamples :
    resolve ⟨[3,3,2],[2,3,3],[3,2,0],[2,2,0]⟩ = 0 ∧
    resolve ⟨[3,3,2],[2,3,3],[3,2,0],[2,2,2]⟩ = 2 ∧
    resolve ⟨[3,3,2],[2,3,3],[3,2,2],[2,0,0]⟩ = 0 ∧
    resolve ⟨[3,3,2],[2,3,3],[3,2,2],[2,2,0]⟩ = 2 := by decide

end Foundra.AuraFive.Reserve
