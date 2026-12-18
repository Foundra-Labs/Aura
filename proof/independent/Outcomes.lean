import Sequence

/-! Review agreement determines the result. Both independent delivery orders
    preserve it, including a payout to a winner and return of the other reserve.
    The serialized inputs follow the same empty-wallet convention as Sequence. -/
set_option warningAsError true
open LeanSVM LeanSVM.Verify
namespace Foundra.AuraIndependentMarket.Payment
open Svm (rentExemptMinimum)
open AuraChallengeMarket (ReviewQuorum NoReviewQuorum refundedDispute reviewsOffset reviewStatus)
open AuraProofMarket (voteSize reportAt acceptedVerdict)
open DirectRange (paidYes paidNo refundedInconclusive)

variable {a b c s t : SvmState} {rent : Svm.RentSysvar} {side status : UInt64}

def ReviewTag (verdict : UInt64) : Prop :=
  verdict = paidYes ∨ verdict = paidNo ∨ verdict = refundedInconclusive

/-- Occupied slots contain only verdicts admitted by submitEvidence.
    No premise requires agreement, occupancy, or a particular winner. -/
def ValidReviews (s : SvmState) : Prop :=
  let first := Seal.data + reviewsOffset
  let valid := fun p => s.readU64 p = 0 ∨ ReviewTag (s.readU64 p)
  valid first ∧ valid (first + voteSize) ∧ valid (first + voteSize + voteSize)

/-- Read the result directly from the stored verdicts and evidence digests.
    reviewTotal rules out the error branch, even on malformed slots. -/
def outcome (s : SvmState) : UInt64 :=
  match acceptedVerdict (Seal.data + reviewsOffset) s with
  | .ok v _ => reviewStatus v
  | .err _ _ => 0

theorem outcomeQuorum {digest : Pubkey} (q : ReviewQuorum Seal.data s status digest) :
    outcome s = status := by
  have h := (AuraProofMarket.acceptedVerdictExactlyQuorum _ _ _ q.nonzero).mpr ⟨digest,q⟩
  simp only [outcome,h,reviewStatus,beq_iff_eq, q.nonzero, ↓reduceIte]

theorem outcomeRefund (q : NoReviewQuorum Seal.data s) :
    outcome s = refundedDispute := by
  simp only [outcome,AuraChallengeMarket.noReviewQuorumIff.mp q]
  rfl

theorem outcomeTotal (s : SvmState) :
    (NoReviewQuorum Seal.data s ∧ outcome s = refundedDispute) ∨
     ∃ digest, ReviewQuorum Seal.data s (outcome s) digest := by
  by_cases q : ∃ verdict digest, ReviewQuorum Seal.data s verdict digest
  · obtain ⟨v,d,h⟩ := q
    exact .inr ⟨d, by rwa [outcomeQuorum h]⟩
  · exact .inl ⟨q,outcomeRefund q⟩

theorem ValidReviews.quorum (valid : ValidReviews s) {digest : Pubkey}
    (q : ReviewQuorum Seal.data s status digest) : ReviewTag status := by
  have slot {p : Ptr} (tag : s.readU64 p = 0 ∨ ReviewTag (s.readU64 p))
      (vote : reportAt s p = some (status,digest)) : ReviewTag status := by
    simp only [reportAt] at vote
    split at vote
    · contradiction
    · rename_i occupied
      have eq : s.readU64 p = status := congrArg Prod.fst (Option.some.inj vote)
      exact eq ▸ tag.resolve_left occupied
  rcases valid with ⟨one,two,_⟩
  rcases q with h | h | h
  · exact slot one h.1
  · exact slot one h.1
  · exact slot two h.1

/-- A supported review decision occurs exactly for an agreeing pair on
    that verdict and digest. All other supported disputes become refunds. -/
theorem outcomeExact (valid : ValidReviews s) (v : UInt64) :
    outcome s = v ↔
      (NoReviewQuorum Seal.data s ∧ v = refundedDispute) ∨
      (ReviewTag v ∧ ∃ digest, ReviewQuorum Seal.data s v digest) := by
  constructor
  · rintro rfl
    rcases outcomeTotal s with h | ⟨d,q⟩
    · exact .inl h
    · exact .inr ⟨valid.quorum q,d,q⟩
  · rintro (⟨h,rfl⟩ | ⟨_,_,h⟩)
    · exact outcomeRefund h
    · exact outcomeQuorum h

theorem outcomeBounds (valid : ValidReviews s) :
    paidYes ≤ outcome s ∧ outcome s ≤ refundedDispute := by
  rcases (outcomeExact valid _).mp rfl with ⟨_,eq⟩ | ⟨eq | eq | eq,_⟩ <;> rw [eq] <;> decide

def award (s : SvmState) (v i : UInt64) : Nat :=
  entitlement v i (s.readU64 (field DirectRange.yesStakeOffset))
    (s.readU64 (field DirectRange.noStakeOffset)) (s.readU64 (field reserveOffset))

structure FundedResult (s : SvmState) (rent : Svm.RentSysvar) (status : UInt64) : Prop where
  version : s.readU64 (field AuraProofMarket.versionOffset) = schemaVersion
  result : s.readU64 (field 0) = status
  bounded : fits s
  funded : solvent s (rentExemptMinimum rent recordSize.toNat)
  covered : rentExemptMinimum rent 0 ≤ (s.readU64 (field reserveOffset)).toNat

private theorem flip (v : side < 2) : 1 - side < 2 ∧ 1 - (1 - side) = side := by
  have h : side.toNat < 2 := UInt64.lt_iff_toNat_lt.mp v
  have d : side = 0 ∨ side = 1 := by
    simp only [← UInt64.toNat_inj, UInt64.toNat_zero, UInt64.toNat_one]
    omega
  rcases d with rfl | rfl <;> decide

private theorem markerBound (i : UInt64) : releasedOffset i ≤ 944 := by
  unfold releasedOffset
  split <;> decide

private theorem versionKept {value : UInt64}
    (p : Paid b c (releasedOffset side) (releasedOffset (1-side)) value) :
    c.readU64 (field AuraProofMarket.versionOffset) = b.readU64 (field AuraProofMarket.versionOffset) := by
  apply readU64_eq_of_memEqRange (by decide)
  intro x hx
  apply p.frame x
  · apply not_inSpan_of_spansDisjoint _ hx
    unfold releasedOffset
    split <;> unfold spansDisjoint <;> decide
  · exact not_inSpan_of_spansDisjoint (by unfold spansDisjoint; decide) hx
  · exact not_inSpan_of_spansDisjoint (by unfold spansDisjoint; decide) hx

theorem FundedResult.step (base : FundedResult a rent status)
    (terminal : paidYes ≤ status ∧ status ≤ refundedDispute) (v : side < 2)
    (fresh : a.readU64 (field (releasedOffset side)) = 0) (next : Repack a b side) :
    ∃ c, entrypoint Seal.input b = .ok () c ∧ RentOK rent b c ∧
      (c.readU64 (balance wallet)).toNat = award a status side ∧
      (c.readU64 (balance record)).toNat + award a status side = (a.readU64 (balance record)).toNat ∧
      c.readU64 (field (releasedOffset side)) = 1 ∧
      c.readU64 (field (releasedOffset (1-side))) = a.readU64 (field (releasedOffset (1-side))) ∧
      (∀ i, award c status i = award a status i) ∧ FundedResult c rent status := by
  have carried : FundedResult b rent status := by
    rcases base with ⟨hv,hr,hf,hb,hc⟩
    constructor <;> simp (disch := decide) only [solvent,due,gross,fits,next.sameBalance,next.sameData]
    all_goals assumption
  have ready : Eligible b programAddr side := by
    refine ⟨next.owned, carried.version, v, ?_, ?_, next.wire.recipient, next.writable,
      next.recipient, (next.sameData _ (markerBound side)).trans fresh⟩
    · exact carried.result.symm ▸ terminal.1
    · exact carried.result.symm ▸ terminal.2
  obtain ⟨c,value,ok,p,credit,remain,fit,_,_,allowed⟩ :=
    rentSafeRelease rent ready carried.bounded carried.funded carried.covered next.empty
  have exactCredit : (c.readU64 (balance wallet)).toNat = award a status side := by
    rw [credit,gross,carried.result]
    simp (disch := decide) only [award,next.sameData]
  have amount : value.toNat = award a status side := by
    rwa [p.credit,next.empty,UInt64.toNat_zero,Nat.zero_add] at exactCredit
  refine ⟨c,next.wire.entry.trans ok,allowed,exactCredit,?_,p.marked,
    p.untouched.trans (next.sameData _ (markerBound _)),?_,versionKept p |>.trans carried.version,
    p.status.trans carried.result,fit,remain,?_⟩
  · rw [←amount,p.debit,next.sameBalance]
  · intro i
    simp (disch := decide) only [award,p.yesStake,p.noStake,p.reserve,next.sameData]
  · rw [p.reserve]
    exact carried.covered

/-- Premises of the three-instruction result, all before finalization. -/
structure Dispute (s : SvmState) (rent : Svm.RentSysvar) : Prop where
  count : s.readU64 Seal.input = 1
  full : s.readU8 record = ABI.nonDupMarker
  size : s.readU64 (record + ABI.accDataLenOffset) = recordSize
  len : s.readU64 Seal.instructionLength = 8
  op : s.readU64 Seal.instruction = 3
  owned : PublicMarket.writableOwned record Seal.programId recordSize s = .ok () s
  live : requireLive record s = .ok () s
  version : s.readU64 (field AuraProofMarket.versionOffset) = schemaVersion
  sp : s.stackSp = 0x200001000
  reported : s.readU64 (Seal.data + DirectRange.resolveByOffset) ≤ s.slot
  disputed : AuraChallengeMarket.Disputed Seal.data s
  ready : s.readU64 (Seal.data + AuraChallengeMarket.resolveByOffset) ≤ s.slot
  valid : ValidReviews s
  yes : s.readU64 (field yesReleasedOffset) = 0
  no : s.readU64 (field noReleasedOffset) = 0
  covered : rentExemptMinimum rent 0 ≤ (s.readU64 (field reserveOffset)).toNat
  available : rentExemptMinimum rent recordSize.toNat +
    (s.readU64 (field DirectRange.yesStakeOffset)).toNat +
    (s.readU64 (field DirectRange.noStakeOffset)).toNat +
    2 * (s.readU64 (field reserveOffset)).toNat ≤ (s.readU64 (balance record)).toNat

private theorem keptWord (d : Seal.Sealed s t status) (off : UInt64)
    (lo : Seal.input ≤ field off) (hi : (field off).toNat + 8 ≤ 2^64)
    (status : spansDisjoint Seal.flag 8 (field off) 8)
    (time : spansDisjoint Seal.closedAt 8 (field off) 8) :
    t.readU64 (field off) = s.readU64 (field off) := by
  apply readU64_eq_of_memEqRange hi
  intro x hx
  exact d.frame x (UInt64.le_trans lo (UInt64.le_iff_toNat_le.mpr hx.1))
    (not_inSpan_of_spansDisjoint status hx) (not_inSpan_of_spansDisjoint time hx)

theorem Dispute.finalize (h : Dispute s rent) :
    ∃ t, entrypoint Seal.input s = .ok () t ∧ Seal.Sealed s t (outcome s) ∧
      FundedResult t rent (outcome s) ∧ (∀ i, t.readU64 (field (releasedOffset i)) = 0) ∧
      (∀ i, award t (outcome s) i = award s (outcome s) i) := by
  obtain ⟨t,ok,d⟩ := Seal.disputedFinalize h.owned h.live h.sp h.reported h.disputed h.ready
    (outcomeTotal s)
  have bal : t.readU64 (balance record) = s.readU64 (balance record) := d.escrow
  have funded : rentExemptMinimum rent recordSize.toNat +
      (t.readU64 (field DirectRange.yesStakeOffset)).toNat +
      (t.readU64 (field DirectRange.noStakeOffset)).toNat +
      2 * (t.readU64 (field reserveOffset)).toNat ≤ (t.readU64 (balance record)).toNat := by
    simp (disch := first | decide | unfold spansDisjoint; decide) only [bal, keptWord d]
    exact h.available
  obtain ⟨solv,fit⟩ := fundedAtSeal funded
  refine ⟨t,(Seal.oneAccount h.count h.full h.size h.len h.op).trans ok, d,
    ⟨?_,d.result,fit,solv,?_⟩,?_,?_⟩
  · exact (keptWord d _ (by decide) (by decide) (by unfold spansDisjoint; decide)
      (by unfold spansDisjoint; decide)).trans h.version
  · rw [keptWord d _ (by decide) (by decide) (by unfold spansDisjoint; decide)
      (by unfold spansDisjoint; decide)]
    exact h.covered
  · intro i
    unfold releasedOffset
    split <;> rw [keptWord d _ (by decide) (by decide) (by unfold spansDisjoint; decide)
      (by unfold spansDisjoint; decide)]
    · exact h.yes
    · exact h.no
  · intro i
    simp (disch := first | decide | unfold spansDisjoint; decide) only [award, keptWord d]

/-- For either first side, the one-account decision and both independent
    empty-wallet instructions return success on every valid successive
    serialization. Both debits are exact and both claims are consumed. -/
theorem disputedBothOrders (h : Dispute s rent) (v : side < 2) :
    ∃ t, entrypoint Seal.input s = .ok () t ∧ Seal.Sealed s t (outcome s) ∧
    ∀ b, Repack t b side →
    ∃ c, entrypoint Seal.input b = .ok () c ∧ RentOK rent b c ∧
      (c.readU64 (balance wallet)).toNat = award s (outcome s) side ∧
    ∀ d, Repack c d (1-side) →
    ∃ e, entrypoint Seal.input d = .ok () e ∧ RentOK rent d e ∧
      (e.readU64 (balance wallet)).toNat = award s (outcome s) (1-side) ∧
      e.readU64 (field (releasedOffset side)) = 1 ∧
      e.readU64 (field (releasedOffset (1-side))) = 1 ∧
      e.readU64 (field 0) = (outcome s) ∧
      rentExemptMinimum rent recordSize.toNat ≤ (e.readU64 (balance record)).toNat ∧
      (e.readU64 (balance record)).toNat + award s (outcome s) side + award s (outcome s) (1-side) =
        (s.readU64 (balance record)).toNat := by
  obtain ⟨t,ok,done,base,fresh,claims⟩ := h.finalize
  refine ⟨t,ok,done,?_⟩
  intro b first
  obtain ⟨c,ok1,rent1,paid1,debit1,taken1,free,same,base'⟩ := base.step (outcomeBounds h.valid) v (fresh _) first
  refine ⟨c,ok1,rent1,paid1.trans (claims _),?_⟩
  intro d second
  obtain ⟨v',reverse⟩ := flip v
  obtain ⟨e,ok2,rent2,paid2,debit2,taken2,stays,_,last⟩ :=
    base'.step (outcomeBounds h.valid) v' (free.trans (fresh _)) second
  rw [reverse] at stays
  refine ⟨e,ok2,rent2,paid2.trans ((same _).trans (claims _)),stays.trans taken1,taken2,
    last.result,?_,?_⟩
  · have funded := last.funded
    unfold solvent at funded
    omega
  · have bal : t.readU64 (balance record) = s.readU64 (balance record) := done.escrow
    rw [claims,bal] at debit1
    rw [same,claims] at debit2
    omega

end Foundra.AuraIndependentMarket.Payment
