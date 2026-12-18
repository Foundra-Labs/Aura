import Resolution

/-! Conditional correctness against an external ruling. A reference must be
    established for this wager by the evidence rule. Nothing here infers an
    event, authenticates a document or identifies a person from an on-chain hash.
    Soundness means agreement with that external reference, not mere agreement
    between two wallets. -/
set_option warningAsError true
open LeanSVM LeanSVM.Verify
namespace Foundra.AuraIndependentMarket.Payment
open AuraChallengeMarket (ReviewQuorum NoReviewQuorum refundedDispute)
open AuraProofMarket (reportAt)
open DirectRange (paidYes paidNo refundedInconclusive)

/-- The agreed rule's correct verdict and authenticated evidence digest are
    *parameters*. The type checks only the verdict domain. -/
structure Ruling where
  verdict : UInt64
  digest : Pubkey
  supported : ReviewTag verdict

variable {s : SvmState} {fact : Ruling} {rent : Svm.RentSysvar} {first : UInt64}

/-- Abstention cannot introduce an incorrect pair. -/
def SoundSlot (s : SvmState) (fact : Ruling) (slot : Ptr) : Prop :=
  reportAt s slot = none ∨ reportAt s slot = some (fact.verdict,fact.digest)

def TwoSound (s : SvmState) (fact : Ruling) : Prop :=
  (SoundSlot s fact reviewA ∧ SoundSlot s fact reviewB) ∨
  (SoundSlot s fact reviewA ∧ SoundSlot s fact reviewC) ∨
  (SoundSlot s fact reviewB ∧ SoundSlot s fact reviewC)

/-- Read two complete, correct pairs in distinct stored slots. This does
    not assume a status, a successful handler invocation or a payout. -/
def TwoComplete (s : SvmState) (fact : Ruling) : Prop :=
  let reports := fun p => reportAt s p = some (fact.verdict,fact.digest)
  (reports reviewA ∧ reports reviewB) ∨
  (reports reviewA ∧ reports reviewC) ∨
  (reports reviewB ∧ reports reviewC)

theorem TwoComplete.sound (done : TwoComplete s fact) : TwoSound s fact := by
  rcases done with ⟨a,b⟩ | ⟨a,c⟩ | ⟨b,c⟩
  · exact .inl ⟨.inr a,.inr b⟩
  · exact .inr (.inl ⟨.inr a,.inr c⟩)
  · exact .inr (.inr ⟨.inr b,.inr c⟩)

private theorem overlap {slot : Ptr} {v : UInt64} {d : Pubkey}
    (h : SoundSlot s fact slot) (cast : reportAt s slot = some (v,d)) :
    v = fact.verdict ∧ d = fact.digest := by
  rcases h with empty | same
  · rw [empty] at cast
    contradiction
  · exact Prod.mk.inj (Option.some.inj (cast.symm.trans same))

/-- Every pair of positions intersects the two sound positions. Agreement
    on the wrong verdict or on a substitute digest is impossible. -/
theorem soundQuorum {v : UInt64} {d : Pubkey}
    (sound : TwoSound s fact) (q : ReviewQuorum Seal.data s v d) :
    v = fact.verdict ∧ d = fact.digest := by
  rcases sound with ⟨a,b⟩ | ⟨a,c⟩ | ⟨b,c⟩ <;>
    rcases q with ⟨x,y⟩ | ⟨x,z⟩ | ⟨y,z⟩
  · exact overlap a x
  · exact overlap a x
  · exact overlap b y
  · exact overlap a x
  · exact overlap a x
  · exact overlap c z
  · exact overlap b y
  · exact overlap c z
  · exact overlap b y

theorem completeOutcome (done : TwoComplete s fact) : outcome s = fact.verdict :=
  outcomeQuorum (digest := fact.digest) done

theorem correctOrRefund (sound : TwoSound s fact) :
    (outcome s = fact.verdict ∧ TwoComplete s fact) ∨
      (outcome s = refundedDispute ∧ NoReviewQuorum Seal.data s) := by
  rcases outcomeTotal s with ⟨missing,refund⟩ | ⟨d,q⟩
  · exact .inr ⟨refund,missing⟩
  · obtain ⟨v,eq⟩ := soundQuorum sound q
    rw [v,eq] at q
    exact .inl ⟨v,q⟩

theorem exactRulingIff (sound : TwoSound s fact) :
    outcome s = fact.verdict ↔ TwoComplete s fact := by
  refine ⟨?_,completeOutcome⟩
  intro eq
  rcases correctOrRefund sound with ⟨_,done⟩ | ⟨refund,_⟩
  · exact done
  · rw [eq] at refund
    rcases fact.supported with h | h | h <;> rw [h] at refund <;> contradiction

/-- A direct statement of correctness for either delivery order. -/
def SettlesAs (s : SvmState) (rent : Svm.RentSysvar) (first verdict : UInt64) : Prop :=
  ∃ t c e, entrypoint Seal.input s = .ok () t ∧
    Seal.Sealed s t verdict ∧
    entrypoint Seal.input (repackInput t first) = .ok () c ∧
    RentOK rent (repackInput t first) c ∧
    (c.readU64 (balance wallet)).toNat = award s verdict first ∧
    entrypoint Seal.input (repackInput c (1-first)) = .ok () e ∧
    RentOK rent (repackInput c (1-first)) e ∧
    (e.readU64 (balance wallet)).toNat = award s verdict (1-first) ∧
    e.readU64 (field (releasedOffset first)) = 1 ∧
    e.readU64 (field (releasedOffset (1-first))) = 1 ∧
    e.readU64 (field 0) = verdict ∧
    Svm.rentExemptMinimum rent recordSize.toNat ≤ (e.readU64 (balance record)).toNat ∧
    (e.readU64 (balance record)).toNat + award s verdict first + award s verdict (1-first) =
      (s.readU64 (balance record)).toNat

/-- Two complete reports of the independently established pair force the
    correct result and both correct credits, regardless of the third slot. -/
theorem completePayout (pending : Pending s rent) (order : first < 2)
    (done : TwoComplete s fact) :
    outcome s = fact.verdict ∧ SettlesAs s rent first fact.verdict := by
  have selected := completeOutcome done
  refine ⟨selected,?_⟩
  rw [← selected]
  exact resolveDispute pending order

theorem soundPayout (pending : Pending s rent) (order : first < 2)
    (sound : TwoSound s fact) :
    (TwoComplete s fact ∧ SettlesAs s rent first fact.verdict) ∨
    (NoReviewQuorum Seal.data s ∧ SettlesAs s rent first refundedDispute) := by
  rcases correctOrRefund sound with ⟨_,done⟩ | ⟨refund,missing⟩
  · exact .inl ⟨done,(completePayout pending order done).2⟩
  · refine .inr ⟨missing,?_⟩
    rw [← refund]
    exact resolveDispute pending order

/-- With two sound slots, even abstention cannot permit a different
    decisive result. This quantifies over actual successful finalizations. -/
theorem wrongAwardImpossible {t : SvmState} (pending : Pending s rent)
    (sound : TwoSound s fact) (ok : entrypoint Seal.input s = .ok () t)
    (decisive : t.readU64 Seal.flag = paidYes ∨ t.readU64 Seal.flag = paidNo) :
    t.readU64 Seal.flag = fact.verdict ∧ TwoComplete s fact := by
  obtain ⟨_,success,sealedOutcome,_⟩ := pending.dispute.finalize
  rw [ok] at success
  cases success
  rw [sealedOutcome.result] at decisive ⊢
  rcases correctOrRefund sound with correct | ⟨refund,_⟩
  · exact correct
  · rw [refund] at decisive
    rcases decisive with h | h <;> contradiction

/-- No deterministic rule of the observed state alone can get both
    possible external outcomes right when the same state permits either. -/
theorem indistinguishableVerdicts (possible : SvmState → UInt64 → Prop)
    (yes : possible s paidYes) (no : possible s paidNo) (select : SvmState → UInt64) :
    ¬ ∀ verdict, possible s verdict → select s = verdict := by
  intro correct
  exact (show paidYes ≠ paidNo by decide) ((correct _ yes).symm.trans (correct _ no))

/-- This obstruction concerns the actual amounts too, not just the status
    code. With positive stakes, switching the winner changes the Yes credit. -/
theorem indistinguishablePayouts (possible : SvmState → UInt64 → Prop)
    (yes : possible s paidYes) (no : possible s paidNo)
    (pot : 0 < (s.readU64 (field DirectRange.yesStakeOffset)).toNat +
               (s.readU64 (field DirectRange.noStakeOffset)).toNat)
    (pay : SvmState → UInt64 → Nat) :
    ¬ ∀ verdict, possible s verdict → ∀ side : UInt64, side < 2 →
      pay s side = award s verdict side := by
  intro correct
  have equal := (correct _ yes 0 (by decide)).symm.trans (correct _ no 0 (by decide))
  simp [award,entitlement,paidYes,paidNo] at equal
  omega

end Foundra.AuraIndependentMarket.Payment
