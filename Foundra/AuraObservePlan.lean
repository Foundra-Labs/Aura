import Foundra.AuraObserveTally

/-! An explicit measurement and availability model. The plan is public
    before funding. The labels describe claimed common causes and routes.
    Physical independence, calibration, completeness of this dependency
    description and delivery through surviving routes are premises.
    A compromised capture domain may lie, tell the truth or withhold. -/
set_option warningAsError true
namespace Foundra.AuraObserveMarket.Plan
open AuraTruthRule (decideResult)

structure Site where
  domain : Fin 3
  primary : Fin 5
  backup : Fin 5
  deriving DecidableEq

def plan : List Site :=
  [⟨0,0,2⟩,⟨0,0,3⟩,⟨0,0,4⟩,⟨1,1,2⟩,⟨1,1,3⟩,⟨1,1,4⟩,⟨2,2,3⟩,⟨2,0,1⟩,⟨2,0,1⟩]

def affected (d : Fin 3) (s : Site) : Bool := s.domain == d

def isolated (i j : Fin 5) (s : Site) : Bool :=
  (s.primary == i || s.primary == j) && (s.backup == i || s.backup == j)

theorem coverage :
    plan.length = 9 ∧
    (∀ d, plan.countP (affected d) ≤ 3) ∧
    (∀ i j, plan.countP (isolated i j) ≤ 2) := by decide

structure Score where
  a : UInt64
  b : UInt64

def result (x : Score) := decideResult 1 x.a x.b

theorem resultValid (x : Score) : outcome (result x) := by
  unfold result decideResult outcome
  split
  · exact .inl rfl
  split
  · exact .inr (.inl rfl)
  · exact .inr (.inr rfl)

theorem resultNe (x : Score) : result x ≠ 0 := by
  rcases resultValid x with h|h|h <;> rw [h] <;> decide

-- Error is measured separately on A and B, in unbounded arithmetic.
def Close (ε : Nat) (x y : Score) : Prop :=
  x.a.toNat ≤ y.a.toNat + ε ∧ y.a.toNat ≤ x.a.toNat + ε ∧
  x.b.toNat ≤ y.b.toNat + ε ∧ y.b.toNat ≤ x.b.toNat + ε

def Separated (ε : Nat) (x : Score) : Prop :=
  ε = 0 ∨ x.a.toNat + 2 * ε < x.b.toNat ∨ x.b.toNat + 2 * ε < x.a.toNat

theorem measured {x y : Score} {ε : Nat} (margin : Separated ε x) (cal : Close ε x y) :
    result y = result x := by
  unfold Separated at margin
  unfold Close at cal
  have ab : y.a < y.b ↔ x.a < x.b := by
    simp only [UInt64.lt_iff_toNat_lt]
    omega
  have ba : y.b < y.a ↔ x.b < x.a := by
    simp only [UInt64.lt_iff_toNat_lt]
    omega
  simp only [result,decideResult,Bool.and_eq_true,decide_eq_true_eq,ab,ba]

/-- The strict margin matters. A tie reading is possible for opposite
    true winners at a gap of twice the per-score error. -/
theorem tooClose :
    Close 1 ⟨3,1⟩ ⟨2,2⟩ ∧ Close 1 ⟨1,3⟩ ⟨2,2⟩ ∧
    result ⟨3,1⟩ ≠ result ⟨1,3⟩ := by unfold Close; decide

structure Reading where
  site : Site
  value : Option Score

def code (r : Reading) : UInt64 :=
  match r.value with
  | some y => result y
  | none => 0

def Calibrated (d : Fin 3) (ε : Nat) (x : Score) (l : List Reading) : Prop :=
  ∀ r ∈ l, affected d r.site = false → ∀ y, r.value = some y → Close ε x y

def Delivered (d : Fin 3) (i j : Fin 5) (l : List Reading) : Prop :=
  ∀ r ∈ l, affected d r.site = false → isolated i j r.site = false → ∃ y, r.value = some y

variable {d : Fin 3} {i j : Fin 5} {ε : Nat} {x : Score} {l : List Reading}

private theorem noError {r : Reading} (margin : Separated ε x)
    (cal : ∀ y, r.value = some y → Close ε x y) : code r = 0 ∨ code r = result x := by
  unfold code
  cases h : r.value with
  | none => exact .inl rfl
  | some y => exact .inr (measured margin (cal y h))

/-- No arrival or participation assumption for safety. -/
theorem errorBudget (margin : Separated ε x) (cal : Calibrated d ε x l) :
    errors (l.map code) (result x) ≤ (l.map Reading.site).countP (affected d) := by
  unfold errors
  induction l with
  | nil => simp
  | cons r rs ih =>
    have tail := ih (fun t ht => cal t (by simp [ht]))
    simp only [List.map_cons,List.length_cons,List.count_cons,List.countP_cons,beq_iff_eq]
    cases h : affected d r.site
    · have cover := noError margin (cal r (by simp) h)
      simp only [Bool.false_eq_true,↓reduceIte]
      rcases cover with eq|eq <;> rw [eq] <;> simp only [↓reduceIte] <;> omega
    · simp only [↓reduceIte]
      omega

/-- Count only truthful available seats, never depending on a bad seat. -/
theorem support (margin : Separated ε x) (cal : Calibrated d ε x l)
    (paths : Delivered d i j l) :
    l.length ≤ (l.map code).count (result x) +
      (l.map Reading.site).countP (affected d) + (l.map Reading.site).countP (isolated i j) := by
  induction l with
  | nil => simp
  | cons r rs ih =>
    have tail := ih (fun t ht => cal t (by simp [ht])) (fun t ht => paths t (by simp [ht]))
    simp only [List.map_cons,List.length_cons,List.count_cons,List.countP_cons,beq_iff_eq]
    cases h : affected d r.site
    · cases g : isolated i j r.site
      · obtain ⟨y,val⟩ := paths r (by simp) h g
        have exactCode : code r = result x := by
          simp only [code,val,measured margin (cal r (by simp) h y val)]
        rw [exactCode]
        simp only [↓reduceIte,Bool.false_eq_true]
        omega
      · simp only [↓reduceIte]
        omega
    · simp only [↓reduceIte]
      omega

theorem safePlan (layout : l.map Reading.site = plan) (margin : Separated ε x)
    (cal : Calibrated d ε x l) :
    errors (l.map code) (result x) ≤ 3 := by
  have proof := errorBudget margin cal
  rw [layout] at proof
  exact Nat.le_trans proof (coverage.2.1 d)

theorem enoughPlan (layout : l.map Reading.site = plan) (margin : Separated ε x)
    (cal : Calibrated d ε x l) (paths : Delivered d i j l) :
    4 ≤ (l.map code).count (result x) := by
  have bound := support margin cal paths
  rw [layout] at bound
  have size := congrArg List.length layout
  rw [List.length_map,coverage.1] at size
  have bad := coverage.2.1 d
  have down := coverage.2.2 i j
  omega

theorem planResolves (layout : l.map Reading.site = plan) (margin : Separated ε x)
    (cal : Calibrated d ε x l) (paths : Delivered d i j l) :
    resolve (l.map code) = result x := by
  have size := congrArg List.length layout
  rw [List.length_map,coverage.1] at size
  exact enough (by rw [List.length_map,size]) (resultValid x) (safePlan layout margin cal)
    (enoughPlan layout margin cal paths)

end Foundra.AuraObserveMarket.Plan
