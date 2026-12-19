import Foundra.AuraIndependentBudget

/-! A settlement rule over an externally supplied final result, and the
    information required for any such rule to pay the real winner. -/
set_option warningAsError true
namespace Foundra.AuraTruthRule
open DirectRange (paidYes paidNo)
open AuraChallengeMarket (refundedDispute)
open AuraIndependentMarket (entitlement)

@[inline] def decideResult (finalFlag scoreA scoreB : UInt64) : UInt64 :=
  if finalFlag == 1 && scoreB < scoreA then paidYes
  else if finalFlag == 1 && scoreA < scoreB then paidNo
  else refundedDispute

variable {finalFlag scoreA scoreB : UInt64}

theorem yesIff :
    decideResult finalFlag scoreA scoreB = paidYes ↔ finalFlag = 1 ∧ scoreB < scoreA := by
  simp only [decideResult,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq]
  unfold paidYes paidNo refundedDispute
  repeat' split
  all_goals grind

theorem noIff :
    decideResult finalFlag scoreA scoreB = paidNo ↔ finalFlag = 1 ∧ scoreA < scoreB := by
  simp only [decideResult,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq]
  unfold paidYes paidNo refundedDispute
  repeat' split
  all_goals grind

theorem refundIff :
    decideResult finalFlag scoreA scoreB = refundedDispute ↔ finalFlag ≠ 1 ∨ scoreA = scoreB := by
  simp only [decideResult,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq]
  unfold paidYes paidNo refundedDispute
  repeat' split
  all_goals grind

/-- The credits are natural numbers, including each side's own reserve.
    Fitting the values into funded accounts is a separate execution condition. -/
theorem yesAmounts (yes no reserve : UInt64)
    (ready : finalFlag = 1) (win : scoreB < scoreA) :
    let v := decideResult finalFlag scoreA scoreB
    v = paidYes ∧ entitlement v 0 yes no reserve = yes.toNat + no.toNat + reserve.toNat ∧
      entitlement v 1 yes no reserve = reserve.toNat := by
  simp [yesIff.mpr ⟨ready,win⟩,entitlement]

theorem noAmounts (yes no reserve : UInt64)
    (ready : finalFlag = 1) (win : scoreA < scoreB) :
    let v := decideResult finalFlag scoreA scoreB
    v = paidNo ∧ entitlement v 0 yes no reserve = reserve.toNat ∧
      entitlement v 1 yes no reserve = yes.toNat + no.toNat + reserve.toNat := by
  simp [noIff.mpr ⟨ready,win⟩,entitlement,paidNo,paidYes]

theorem refundAmounts (yes no reserve : UInt64)
    (undecided : finalFlag ≠ 1 ∨ scoreA = scoreB) :
    let v := decideResult finalFlag scoreA scoreB
    v = refundedDispute ∧ entitlement v 0 yes no reserve = yes.toNat + reserve.toNat ∧
      entitlement v 1 yes no reserve = no.toNat + reserve.toNat := by
  simp [refundIff.mpr undecided, AuraIndependentMarket.refundExact]

/-- An observed transcript can include arbitrary allegations alongside
    the result fields. The executable kernel takes only the latter. -/
def evaluate {Reports : Type} (input : UInt64 × UInt64 × UInt64 × Reports) : UInt64 :=
  decideResult input.1 input.2.1 input.2.2.1

theorem allegationsIrrelevant {Reports : Type} (first second : Reports)
    (flag a b side yes no reserve : UInt64) :
    let u := evaluate (flag,a,b,first)
    let v := evaluate (flag,a,b,second)
    u = v ∧ entitlement u side yes no reserve = entitlement v side yes no reserve :=
  ⟨rfl,rfl⟩

/-! Information limit. A transcript is everything visible to the decision
    rule by its deadline, including all reports, disputes, challenges,
    committee selections and verification outputs. The relation possible
    describes which *decisive external winners* remain consistent with that
    same observation. A rule can always decline to award the pot. -/

def winCode (winner : Bool) : UInt64 := if winner then paidYes else paidNo

def Safe (action : UInt64) (winner : Bool) : Prop :=
  ∀ b, action = winCode b → b = winner

def Pays (action : UInt64) : Prop := ∃ b, action = winCode b

variable {Transcript Tape : Type} {possible : Transcript → Bool → Prop}
  {t : Transcript} {action : UInt64}

/-- Exact local criterion. A safety guarantee quantifies over every
    external winner still possible at the same observed transcript. -/
def SafeAt (possible : Transcript → Bool → Prop) (t : Transcript) (action : UInt64) : Prop :=
  ∀ winner, possible t winner → Safe action winner

def PaysCorrectlyAt (possible : Transcript → Bool → Prop) (t : Transcript)
    (action : UInt64) : Prop :=
  ∀ winner, possible t winner → Safe action winner ∧ Pays action

def Distinguishes (possible : Transcript → Bool → Prop) : Prop :=
  ∀ t, ¬ (possible t true ∧ possible t false)

theorem safeAndPaysIff (winner : Bool) :
    Safe action winner ∧ Pays action ↔ action = winCode winner := by
  constructor
  · rintro ⟨safe,b,paid⟩
    rwa [← safe b paid]
  · intro h
    refine ⟨?_,winner,h⟩
    intro b paid
    have eq := paid.symm.trans h
    cases b <;> cases winner <;> first | rfl | contradiction

theorem ambiguityIffNoPayment (yes : possible t true) (no : possible t false) :
    SafeAt possible t action ↔ ¬ Pays action := by
  constructor
  · rintro safe ⟨b,pay⟩
    have absurd := (safe true yes b pay).symm.trans (safe false no b pay)
    contradiction
  · intro abstains _ _ b pay
    exact (abstains ⟨b,pay⟩).elim

theorem refundOrPendingFails (winner : Bool)
    (h : action = refundedDispute ∨ action = DirectRange.live) :
    Safe action winner ∧ ¬ Pays action := by
  have unpaid : ¬ Pays action := by
    rintro ⟨b,eq⟩
    rcases h with rfl|rfl <;> cases b <;> contradiction
  exact ⟨fun b paid => (unpaid ⟨b,paid⟩).elim,unpaid⟩

theorem localIff (possible : Transcript → Bool → Prop) (t : Transcript) :
    (∃ a, PaysCorrectlyAt possible t a) ↔ ¬ (possible t true ∧ possible t false) := by
  constructor
  · rintro ⟨a,h⟩ ⟨yes,no⟩
    have safe : SafeAt possible t a := fun b p => (h b p).1
    exact (ambiguityIffNoPayment yes no).mp safe (h true yes).2
  · intro unique
    by_cases yes : possible t true
    · refine ⟨winCode true,?_⟩
      intro winner p
      cases winner
      · exact (unique ⟨yes,p⟩).elim
      · exact (safeAndPaysIff _).mpr rfl
    · refine ⟨winCode false,?_⟩
      intro winner p
      cases winner
      · exact (safeAndPaysIff _).mpr rfl
      · exact (yes p).elim

/-- The converse is mathematical existence. It supplies no algorithm or
    trust mechanism for learning which external outcomes are possible. -/
theorem solvableIff (possible : Transcript → Bool → Prop) :
    (∃ resolve : Transcript → UInt64, ∀ t, PaysCorrectlyAt possible t (resolve t)) ↔
      Distinguishes possible := by
  constructor
  · rintro ⟨resolve,ok⟩ t
    exact (localIff possible t).mp ⟨resolve t,ok t⟩
  · intro dist
    have choose := fun t => (localIff possible t).mpr (dist t)
    exact ⟨fun t => Classical.choose (choose t),fun t => Classical.choose_spec (choose t)⟩

/-- Internal randomness cannot guarantee a correct payment in both worlds
    if the observation and random tape are held fixed. -/
theorem fixedTapeLimit (yes : possible t true) (no : possible t false)
    (resolve : Transcript → Tape → UInt64) (tape : Tape) :
    ¬ PaysCorrectlyAt possible t (resolve t tape) :=
  fun ok => (localIff possible t).mp ⟨_,ok⟩ ⟨yes,no⟩

theorem randomSolvableIff (possible : Transcript → Bool → Prop) (tape : Tape) :
    (∃ resolve : Transcript → Tape → UInt64,
      ∀ t r, PaysCorrectlyAt possible t (resolve t r)) ↔ Distinguishes possible := by
  constructor
  · rintro ⟨resolve,h⟩
    exact (solvableIff possible).mp ⟨fun t => resolve t tape,fun t => h t tape⟩
  · intro dist
    obtain ⟨resolve,h⟩ := (solvableIff possible).mpr dist
    exact ⟨fun t _ => resolve t,fun t _ => h t⟩

/-- Sufficient observation for the executable rule. The premise relates
    the *observed* score ordering to the *external* winner. It requires
    evidence outside the pure arithmetic kernel. -/
theorem faithfulResultPays (possible : Transcript → Bool → Prop) (t : Transcript)
    (ready : finalFlag = 1)
    (faithful : ∀ winner, possible t winner →
      if winner then scoreB < scoreA else scoreA < scoreB) :
    PaysCorrectlyAt possible t (decideResult finalFlag scoreA scoreB) := by
  intro winner world
  apply (safeAndPaysIff _).mpr
  cases winner
  · exact noIff.mpr ⟨ready,faithful false world⟩
  · exact yesIff.mpr ⟨ready,faithful true world⟩

/-- Both example worlds share the entire public history through the
    deadline, including three identical false reports of a scoreless tie.
    History may encode any committee, dispute or other public transcript. -/
structure DeadlineView (History : Type) where
  deadline : UInt64
  history : History
  first : UInt64 × UInt64
  second : UInt64 × UInt64
  third : UInt64 × UInt64

variable {History : Type}

def threeTies (deadline : UInt64) (history : History) : DeadlineView History :=
  ⟨deadline,history,(0,0),(0,0),(0,0)⟩

def ThreeFalse (view : DeadlineView History) (winner : Bool) : Prop :=
  ∃ x y : UInt64, (if winner then y < x else x < y) ∧
    view.first ≠ (x,y) ∧ view.second ≠ (x,y) ∧ view.third ≠ (x,y)

theorem oppositeWorlds (deadline : UInt64) (history : History) :
    ThreeFalse (threeTies deadline history) true ∧ ThreeFalse (threeTies deadline history) false := by
  constructor
  · exact ⟨1,0,by simp [threeTies]⟩
  · exact ⟨0,1,by simp [threeTies]⟩

theorem threeFalseLimit (deadline : UInt64) (history : History)
    (resolve : DeadlineView History → Tape → UInt64) (tape : Tape) :
    ¬ PaysCorrectlyAt ThreeFalse (threeTies deadline history)
      (resolve (threeTies deadline history) tape) := by
  obtain ⟨yes,no⟩ := oppositeWorlds deadline history
  exact fixedTapeLimit yes no resolve tape

/-- The ambiguity concerns actual economic credits too. A positive pot
    changes the Yes wallet's entitlement under opposite decisive outcomes. -/
theorem noUniversalCredits (yes : possible t true) (no : possible t false)
    (y n reserve : UInt64) (positive : 0 < y.toNat + n.toNat)
    (pay : Transcript → Tape → UInt64 → Nat) (tape : Tape) :
    ¬ ∀ winner, possible t winner → ∀ side : UInt64, side < 2 →
      pay t tape side = entitlement (winCode winner) side y n reserve := by
  intro correct
  have impossible :=
    (correct true yes 0 (by decide)).symm.trans (correct false no 0 (by decide))
  simp [entitlement,winCode,paidYes,paidNo] at impossible
  omega

end Foundra.AuraTruthRule
