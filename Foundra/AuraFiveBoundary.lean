import Foundra.AuraFiveSettlement
import Foundra.AuraEnforceModel
import Foundra.AuraFiveReserve

/-! What changes when a fifth false report is allowed? -/
set_option warningAsError true
open LeanSVM
namespace Foundra.AuraFive.Boundary
open AuraObserveMarket (rows resolve errors outcome)
open AuraObserveMarket.Wire (input wallet event Finalize Release)
open AuraObserveMarket.Delivery (field)

variable {r : List UInt64} {t v side : UInt64} {s post : SvmState}

theorem coversFive (h : errors r t ≤ 5) : Model.compatible r t = true := by
  simp [Model.compatible,h]

theorem fiveSafe (ok : Model.accepted r = true) (real : outcome t)
    (bound : errors r t ≤ 5) : resolve r = t :=
  Model.correct ok real (coversFive bound)

/-- Direct row-level guarantee, independent of why those reports were false. -/
theorem finalizeFive (wire : Finalize s) (sp : s.stackSp = 0x200001000)
    (real : outcome t) (bound : errors (rows s wallet) t ≤ 5)
    (ok : entrypoint input s = .ok () post) : post.readU64 (field 0) = t := by
  obtain ⟨pass,run⟩ := (Wire.finalizeIff wire).mp ok
  exact (AuraObserveMarket.Settlement.finalizeExact wire sp run).2.2.1.trans
    (fiveSafe pass real bound)

theorem releaseFive (wire : Release s side) (real : outcome t)
    (bound : errors (rows s event) t ≤ 5) (ok : entrypoint input s = .ok () post) :
    s.readU64 (field 0) = t := by
  obtain ⟨pass,run⟩ := (Wire.releaseIff wire).mp ok
  exact (AuraObserveMarket.Settlement.releaseExact wire run).2.1.trans (fiveSafe pass real bound)

/-- A rule using only these rows may wait (0). Each decision must be right
    for every possible truth with at most five wrong reports. -/
def Safe (rule : List UInt64 → UInt64) : Prop :=
  ∀ xs w, xs.length = 9 → outcome w → errors xs w ≤ 5 → rule xs ≠ 0 → rule xs = w

theorem mustWait {rule : List UInt64 → UInt64} (safe : Safe rule)
    (nine : r.length = 9) (real : outcome t) (other : outcome v) (diff : v ≠ t)
    (bound : errors r t ≤ 5) (many : 5 ≤ r.count v) : rule r = 0 := by
  have rival : errors r v ≤ 5 := by unfold errors; omega
  by_cases done : rule r = 0
  · exact done
  exact (diff ((safe _ _ nine other rival done).symm.trans (safe _ _ nine real bound done))).elim

theorem fiveAgreeHold (nine : r.length = 9) (real : outcome t) (other : outcome v)
    (diff : v ≠ t) (bound : errors r t ≤ 5) (many : 5 ≤ r.count v) :
    Model.accepted r = false := by
  have rival : errors r v ≤ 5 := by unfold errors; omega
  cases ok : Model.accepted r
  · rfl
  exact (diff ((fiveSafe ok other rival).symm.trans (fiveSafe ok real bound))).elim

theorem wrongRequiresSix (ok : Model.accepted r = true) (real : outcome t)
    (wrong : resolve r ≠ t) :
    6 ≤ errors r t ∧ Model.clean (r.take 3) t = false ∧
    Model.clean ((r.drop 3).take 3) t = false ∧ Model.clean (r.drop 6) t = false := by
  have excluded : Model.compatible r t ≠ true := fun h => wrong (Model.correct ok real h)
  simp [Model.compatible] at excluded
  exact ⟨excluded.1.1.1,excluded.1.1.2,excluded.1.2,excluded.2⟩

theorem extension (old : AuraEnforce.Model.compatible r t = true) :
    Model.compatible r t = true := by
  simp only [Model.compatible,AuraEnforce.Model.compatible,Model.clean,AuraEnforce.Model.clean,
    Bool.or_eq_true,decide_eq_true_eq] at *
  grind

/-- Every V10 decision V11 defers has a different possible truth. -/
theorem deferredIff (nine : r.length = 9) (old : AuraEnforce.Model.accepted r = true) :
    Model.accepted r = false ↔
    ∃ w, outcome w ∧ Model.compatible r w = true ∧ resolve r ≠ w := by
  obtain ⟨valid,possible,_⟩ := (AuraEnforce.Model.acceptedIff nine).mp old
  constructor
  · intro hold
    apply Classical.byContradiction
    intro no
    have ok := (Model.acceptedIff nine).mpr ⟨valid,extension possible,
      fun w real fits => Classical.byContradiction fun ne => no ⟨w,real,fits,ne⟩⟩
    exact Bool.false_ne_true (hold.symm.trans ok)
  · rintro ⟨w,real,fits,diff⟩
    cases ok : Model.accepted r
    · rfl
    exact (diff (Model.correct ok real fits)).elim

/-- New decisions have four supporters and five disagreements, no missing
    reports, and no possible V10 world. -/
theorem newlyDecided (nine : r.length = 9) (old : AuraEnforce.Model.accepted r = false)
    (ok : Model.accepted r = true) :
    (∀ w, outcome w → AuraEnforce.Model.compatible r w = false) ∧
    errors r (resolve r) = 5 ∧ r.count (resolve r) = 4 ∧ r.count 0 = 0 := by
  obtain ⟨valid,_,unique⟩ := (Model.acceptedIff nine).mp ok
  have none (w) (real : outcome w) : AuraEnforce.Model.compatible r w = false := by
    cases h : AuraEnforce.Model.compatible r w
    · rfl
    have matched := unique w real (extension h)
    have prior := (AuraEnforce.Model.acceptedIff nine).mpr ⟨valid,matched.symm ▸ h,
      fun _ yes fits => unique _ yes (extension fits)⟩
    exact (Bool.false_ne_true (old.symm.trans prior)).elim
  have lower : 4 < errors r (resolve r) := by
    have fail := none _ valid
    simp [AuraEnforce.Model.compatible] at fail
    exact fail.1.1.1
  have enough : 4 ≤ r.count (resolve r) := by
    rw [AuraObserveMarket.rule nine] at valid ⊢
    split
    · grind
    split
    · grind
    split
    · grind
    · have nz : ¬outcome 0 := by unfold outcome; decide
      grind
  refine ⟨none,?_⟩
  unfold errors at *
  omega

theorem sharedExample :
    AuraEnforce.Model.accepted [3,3,2,2,3,3,3,2,0] = true ∧
    resolve [3,3,2,2,3,3,3,2,0] = 3 ∧
    Model.accepted [3,3,2,2,3,3,3,2,0] = false ∧
    Model.accepted [3,3,2,2,3,3,3,2,2] = false ∧
    Reserve.resolve ⟨[3,3,2],[2,3,3],[3,2,2],[2,2,2]⟩ = 2 := by decide

theorem mixedExample :
    AuraEnforce.Model.accepted [2,3,6,2,3,6,2,2,3] = false ∧
    Model.accepted [2,3,6,2,3,6,2,2,3] = true ∧
    resolve [2,3,6,2,3,6,2,2,3] = 2 := by decide

theorem elevenThenTwelve :
    Reserve.resolve ⟨[2,2,2],[2,2,2],[3,3,3],[3,3,0]⟩ = 0 ∧
    Reserve.resolve ⟨[2,2,2],[2,2,2],[3,3,3],[3,3,3]⟩ = 3 := by decide

end Foundra.AuraFive.Boundary
