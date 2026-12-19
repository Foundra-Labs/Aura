/-! The exact information bound for a decisive two-way event.

One position per distinct observer in roster order. The same list is visible
regardless of which external world produced it. Each position is absent or
records one immutable observation of the winner. A wrong observation includes
an honest sensor error. The bounds count *positions*, including every copy
of a shared error. Authentication and independence are external assumptions.
-/
set_option warningAsError true
namespace Foundra.AuraObserveLimit

abbrev View := List (Option Bool)
abbrev Trace := Nat → View

/-- The hidden winner is a parameter of the model, never an input to the rule. -/
def Possible (n f e : Nat) (rows : View) (winner : Bool) : Prop :=
  rows.length = n ∧ rows.count (some (!winner)) ≤ f ∧ rows.count none ≤ e

def Correct (n f e : Nat) (resolve : View → Option Bool) : Prop :=
  ∀ rows winner, Possible n f e rows winner → resolve rows = some winner

/-- The output none means wait. Even on an inconsistent view with two
    certificates the rule does not use an arbitrary tie-break. -/
def resolveAt (f : Nat) (rows : View) : Option Bool :=
  if f < rows.count (some true) then
    if f < rows.count (some false) then none else some true
  else if f < rows.count (some false) then some false else none

variable {n f e : Nat} {rows : View} {winner selected : Bool}

theorem countPartition (r : View) (w : Bool) :
    r.count (some w) + r.count (some (!w)) + r.count none = r.length := by
  induction r with
  | nil => simp
  | cons row rest ih =>
    cases row with
    | none => simp; omega
    | some b => cases b <;> cases w <;> simp at * <;> omega

/-- Safety at *every* intermediate view, even if nobody else reports. -/
theorem safe (bounded : rows.count (some (!winner)) ≤ f)
    (done : resolveAt f rows = some selected) : selected = winner := by
  cases winner <;> simp only [Bool.not_true, Bool.not_false] at bounded
  · simp [resolveAt,Nat.not_lt.mpr bounded] at done
    exact done.2
  · simp [resolveAt,Nat.not_lt.mpr bounded] at done
    exact done.2

theorem sufficient (room : 2 * f + e < n) : Correct n f e (resolveAt f) := by
  rintro r w ⟨length,bounded,absent⟩
  have total := countPartition r w
  have enough : f < r.count (some w) := by omega
  cases w <;> simp only [Bool.not_true, Bool.not_false] at bounded <;>
    simp [resolveAt,enough,Nat.not_lt.mpr bounded]

/-- Erase up to e rows and split the rest into camps of at most f each. -/
def splitView (n f e : Nat) : View :=
  List.replicate (min e n) none ++
  List.replicate (min f (n - e)) (some true) ++
  List.replicate (n - e - f) (some false)

theorem ambiguous (small : n ≤ 2 * f + e) (w : Bool) :
    Possible n f e (splitView n f e) w := by
  cases w <;> simp [Possible,splitView,List.count_replicate] <;> omega

/-- The same input defeats *any* resolver, holding its randomness fixed.
    An unresolved or refunded decision also fails to pay the real winner. -/
theorem fixedTapeLimit {Tape : Type} (small : n ≤ 2 * f + e)
    (rule : View → Tape → Option Bool) (tape : Tape) :
    ¬ Correct n f e (fun r => rule r tape) := by
  intro correct
  have impossible := (correct _ true (ambiguous small true)).symm.trans
    (correct _ false (ambiguous small false))
  contradiction

theorem solvableIff : (∃ rule, Correct n f e rule) ↔ 2 * f + e < n := by
  constructor
  · rintro ⟨rule,correct⟩
    exact Nat.lt_of_not_ge fun small =>
      fixedTapeLimit small (fun r (_ : Unit) => rule r) () correct
  · exact fun room => ⟨_,sufficient room⟩

theorem nine : Correct 9 3 2 (resolveAt 3) := sufficient (by decide)

theorem eight : ¬ ∃ rule, Correct 8 3 2 rule := by rw [solvableIff]; decide

/-- Time here indexes successive snapshots. Later snapshots may fill empty
    positions. They cannot change or remove an observation. -/
structure Observations (n f : Nat) (w : Bool) (trace : Trace) : Prop where
  size : ∀ t, (trace t).length = n
  bounded : ∀ t, (trace t).count (some (!w)) ≤ f
  retained : ∀ i j, i ≤ j → ∀ (k : Nat) b,
    (trace i)[k]? = some (some b) → (trace j)[k]? = some (some b)

def Available (e : Nat) (trace : Trace) : Prop :=
  ∃ t, (trace t).count none ≤ e

variable {trace : Trace}

theorem persistent (h : Observations n f winner trace) (room : 2 * f + e < n)
    {t : Nat} (enough : (trace t).count none ≤ e) :
    ∀ u, t ≤ u → resolveAt f (trace u) = some winner := by
  intro u later
  have includeRows : ∀ a b : View, a.length = b.length →
      (∀ (k : Nat) x, a[k]? = some (some x) → b[k]? = some (some x)) →
      b.count none ≤ a.count none := by
    intro a
    induction a with
    | nil =>
      intro b same _
      have empty : b = [] := List.eq_nil_of_length_eq_zero same.symm
      simp [empty]
    | cons x xs ih =>
      rintro (_|⟨y,ys⟩) same included
      · simp at same
      have tail := ih ys (by simpa using same) (fun k z => included (k+1) z)
      cases x with
      | none => cases y <;> simp <;> omega
      | some z =>
        have head : y = some z := by simpa using included 0 z rfl
        simp [head,tail]
  have absent := includeRows _ _ ((h.size t).trans (h.size u).symm) (h.retained t u later)
  exact sufficient room _ _ ⟨h.size u,h.bounded u,Nat.le_trans absent enough⟩

theorem eventually (h : Observations n f winner trace) (room : 2 * f + e < n)
    (arrives : Available e trace) : ∃ t, ∀ u, t ≤ u → resolveAt f (trace u) = some winner := by
  obtain ⟨t,ready⟩ := arrives
  exact ⟨t,persistent h room ready⟩

/-- A completely truthful roster with all reports delayed past d. -/
def delayed (n d : Nat) (w : Bool) : Trace :=
  fun t => List.replicate n (if t ≤ d then none else some w)

theorem delayedTruthful (n d : Nat) (w : Bool) :
    Observations n 0 w (delayed n d w) ∧ Available 0 (delayed n d w) := by
  refine ⟨⟨fun _ => List.length_replicate,?_,?_⟩,d+1,?_⟩
  · intro t
    cases w <;> by_cases early : t ≤ d <;> simp [delayed,early,List.count_replicate]
  · intro i j later k b seen
    by_cases early : i ≤ d
    · simp [delayed,early,List.getElem?_replicate] at seen
    · have late : ¬ j ≤ d := by omega
      simpa [delayed,early,late] using seen
  · simp [delayed,List.count_replicate]

/-- Even an algorithm with the *whole history* up to a fixed deadline cannot
    guarantee a winner by then from eventual delivery alone. No lies needed. -/
theorem noUniformDeadline (n d : Nat) (rule : Trace → Option Bool)
    (causal : ∀ a b, (∀ t, t ≤ d → a t = b t) → rule a = rule b) :
    ¬ ∀ w tr, Observations n 0 w tr → Available 0 tr → rule tr = some w := by
  intro guaranteed
  have choose := fun w => guaranteed w _ (delayedTruthful n d w).1 (delayedTruthful n d w).2
  have same := causal (delayed n d true) (delayed n d false)
    (fun t early => by simp [delayed,early])
  rw [choose true,choose false] at same
  contradiction

end Foundra.AuraObserveLimit
