import Outcomes
import LeanSVM.Verify.Footprint

/-! The verdict domain needed by the settlement theorem is an invariant of
    successful evidence submissions, starting from empty review slots. -/
set_option warningAsError true
open LeanSVM LeanSVM.Verify
namespace Foundra.AuraIndependentMarket.Payment
open AuraChallengeMarket (writeVote reviewsOffset challengesOffset challengeSize)
open AuraProofMarket (voteSize votesOffset)

variable {s t : SvmState}

abbrev reviewA := Seal.data + reviewsOffset
abbrev reviewB := reviewA + voteSize
abbrev reviewC := reviewB + voteSize

theorem validReviewsEmpty (a : s.readU64 reviewA = 0) (b : s.readU64 reviewB = 0)
    (c : s.readU64 reviewC = 0) : ValidReviews s :=
  ⟨.inl a, .inl b, .inl c⟩

private theorem peel {α : Type} {m : SolanaM α} {f : α → SolanaM Unit}
    (ok : (m >>= f) s = .ok () t) (read : PureM m) :
    ∃ a, f a s = .ok () t := by
  obtain ⟨a,u,h,tail⟩ := (bind_ok_iff ..).mp ok
  exact ⟨a,read.eq_state h ▸ tail⟩

private theorem checked {cond : Bool} {err : UInt64} {f : Unit → SolanaM Unit}
    (ok : (SolanaM.require cond err >>= f) s = .ok () t) :
    cond = true ∧ f () s = .ok () t := by
  obtain ⟨u,r,h,tail⟩ := (bind_ok_iff ..).mp ok
  obtain ⟨pass,rfl⟩ := (require_ok_iff ..).mp h
  exact ⟨pass,tail⟩

private def Slot (s : SvmState) (p : Ptr) := s.readU64 p = 0 ∨ ReviewTag (s.readU64 p)

private def Layout (entry p : Ptr) : Prop :=
  entry.toNat + 8 ≤ 2^64 ∧ (entry+8).toNat + 8 ≤ 2^64 ∧ (entry+16).toNat + 32 ≤ 2^64 ∧
  (entry = p ∨ spansDisjoint entry 8 p 8) ∧ spansDisjoint (entry+8) 8 p 8 ∧
  spansDisjoint (entry+16) 32 p 8

private theorem slotAfterVote {entry digest p : Ptr} {verdict now : UInt64}
    (ok : writeVote entry verdict now digest s = .ok () t)
    (tag : ReviewTag verdict) (before : Slot s p) (bound : p.toNat + 8 ≤ 2^64)
    (layout : Layout entry p) : Slot t p := by
  obtain ⟨b0,b8,b16,d0,d8,d16⟩ := layout
  unfold writeVote at ok
  obtain ⟨_,tail⟩ := peel ok (PureM.loadU64 _ _)
  obtain ⟨_,tail⟩ := peel tail (PureM.require _ _)
  obtain ⟨_,_,store,tail⟩ := (bind_ok_iff ..).mp tail
  obtain ⟨_,_,clock,copy⟩ := (bind_ok_iff ..).mp tail
  have keep := (WritesWithin.pubkeyCopy _ _ b16).readU64_disjoint_span copy bound d16
  rw [(storeU64_ok_iff ..).mp clock,readU64_writeU64_disjoint_span _ _ _ _ b8 bound d8,
    (storeU64_ok_iff ..).mp store,UInt64.add_zero] at keep
  unfold Slot
  rw [keep]
  rcases d0 with rfl|d
  · rw [readU64_writeU64_same']
    exact .inr tag
  · rw [readU64_writeU64_disjoint_span _ _ _ _ b0 bound d]
    exact before

private theorem afterVote {entry digest : Ptr} {verdict now : UInt64}
    (ok : writeVote entry verdict now digest s = .ok () t)
    (tag : ReviewTag verdict) (before : ValidReviews s)
    (shape : Layout entry reviewA ∧ Layout entry reviewB ∧ Layout entry reviewC) :
    ValidReviews t :=
  ⟨slotAfterVote ok tag before.1 (by decide) shape.1,
   slotAfterVote ok tag before.2.1 (by decide) shape.2.1,
   slotAfterVote ok tag before.2.2 (by decide) shape.2.2⟩

private theorem afterCopy {dst src : Ptr} {u : Unit}
    (ok : pubkeyCopy dst src s = .ok u t) (before : ValidReviews s)
    (shape : dst.toNat + 32 ≤ 2^64 ∧ spansDisjoint dst 32 reviewA 8 ∧
      spansDisjoint dst 32 reviewB 8 ∧ spansDisjoint dst 32 reviewC 8) : ValidReviews t := by
  have keep := WritesWithin.pubkeyCopy dst src shape.1
  change Slot t reviewA ∧ Slot t reviewB ∧ Slot t reviewC
  unfold Slot
  rw [keep.readU64_disjoint_span ok (by decide) shape.2.1,
    keep.readU64_disjoint_span ok (by decide) shape.2.2.1,
    keep.readU64_disjoint_span ok (by decide) shape.2.2.2]
  exact before

private theorem afterClock {now : UInt64} (ok : getClockSlot s = .ok now t)
    (sp : s.stackSp = 0x200001000) (before : ValidReviews s) : ValidReviews t := by
  have frame := (getClockSlot_ok_spec _ _ _ (by rw [sp]; decide) (by rw [sp]; decide) ok).2.2
  rw [sp] at frame
  have keep (p : Ptr) (bound : p.toNat + 8 ≤ 2^64)
      (disj : spansDisjoint (0x200001000-40) 40 p 8) : t.readU64 p = s.readU64 p :=
    readU64_eq_of_memEqRange bound (fun x hx => frame x (not_inSpan_of_spansDisjoint disj hx))
  simp (disch := first | decide | unfold spansDisjoint; decide) only [ValidReviews,keep]
  exact before

private theorem proposalPure (v : Ptr) : PureM (AuraChallengeMarket.proposalAt v) := by
  have pair (p q : Ptr) : PureM (AuraProofMarket.matchingVerdict p q) := by
    intro u r w ok
    rw [AuraProofMarket.matchingVerdictReadsExactPair] at ok
    cases ok
    rfl
  unfold AuraChallengeMarket.proposalAt
  refine PureM.bind (pair _ _) fun _ => ?_
  split
  · exact PureM.pure _
  · refine PureM.bind (pair _ _) fun _ => ?_
    split
    · exact PureM.pure _
    · exact PureM.bind (pair _ _) fun _ => PureM.pure _

private theorem samePairPure (p v d : Ptr) : PureM (AuraChallengeMarket.samePair p v d) := by
  unfold AuraChallengeMarket.samePair
  refine PureM.bind (PureM.loadU64 _ _) fun _ => ?_
  split
  · exact PureM.pure _
  · exact PureM.pubkeyEq _ _

private theorem alternativePure (p v d : Ptr) : PureM (AuraChallengeMarket.requireAlternative p v d) := by
  unfold AuraChallengeMarket.requireAlternative
  exact PureM.bind (samePairPure _ _ _) fun _ =>
    PureM.bind (samePairPure _ _ _) fun _ =>
    PureM.bind (samePairPure _ _ _) fun _ => PureM.require _ _

private theorem challengeIndexPure (p v : Ptr) : PureM (AuraChallengeMarket.challengeIndex p v) := by
  unfold AuraChallengeMarket.challengeIndex
  refine PureM.bind (PureM.pubkeyEq _ _) fun _ => ?_
  split
  · exact PureM.pure _
  · exact PureM.bind (PureM.pubkeyEq _ _) fun _ => PureM.pure _

private theorem challengedPure (p : Ptr) : PureM (AuraChallengeMarket.challenged p) := by
  unfold AuraChallengeMarket.challenged
  exact PureM.bind (PureM.loadU64 _ _) fun _ =>
    PureM.bind (PureM.loadU64 _ _) fun _ =>
    PureM.bind (PureM.loadU64 _ _) fun _ => PureM.pure _

private theorem digestPure (p : Ptr) : PureM (ForecastMarket.requireDigest p) := by
  unfold ForecastMarket.requireDigest
  exact PureM.bind (PureM.loadU64 _ _) fun _ =>
    PureM.bind (PureM.loadU64 _ _) fun _ =>
    PureM.bind (PureM.loadU64 _ _) fun _ =>
    PureM.bind (PureM.loadU64 _ _) fun _ => PureM.require _ _

private theorem ownedPure (program : Ptr) :
    PureM (PublicMarket.writableOwned record program recordSize) := by
  unfold PublicMarket.writableOwned ForecastMarket.requireOwnedAccount
  exact PureM.bind (PureM.bind (PureM.requireNonDup _ _) fun _ =>
    PureM.bind (PureM.requireKeyEq _ _ _) fun _ =>
    PureM.bind (PureM.dataLen _) fun _ => PureM.require _ _)
    fun _ => PureM.requireWritable _ _

private theorem livePure : PureM (requireLive record) := by
  unfold requireLive requireVersion PublicMarket.requireStatus
  exact PureM.bind (PureM.bind (PureM.readDataU64 _ _) fun _ => PureM.require _ _)
    fun _ => PureM.bind (PureM.readDataU64 _ _) fun _ => PureM.require _ _

private theorem threeSlots {i : UInt64} (valid : i < 3) : i = 0 ∨ i = 1 ∨ i = 2 := by
  have lt : i.toNat < 3 := UInt64.lt_iff_toNat_lt.mp valid
  simp only [← UInt64.toNat_inj, UInt64.toNat_zero, UInt64.toNat_one, show (2 : UInt64).toNat = 2 by decide]
  omega

/-- The actual submit handler validates the index and verdict before any
    write. Clock scratch space, publisher reports, challenge records and
    review digests cannot corrupt the three verdict words. -/
theorem ValidReviews.submit (valid : ValidReviews s)
    {signer : AccountView} {ix : LeanSVM.ByteSlice} {program : Ptr}
    (sp : s.stackSp = 0x200001000)
    (ok : AuraIndependentMarket.submit record signer ix program s = .ok () t) :
    ValidReviews t := by
  unfold AuraIndependentMarket.submit at ok
  obtain ⟨_,rest⟩ := peel ok (ownedPure _)
  obtain ⟨_,rest⟩ := peel rest livePure
  unfold AuraChallengeMarket.submitEvidence at rest
  obtain ⟨_,rest⟩ := peel rest (PureM.requireNonDup _ _)
  obtain ⟨_,rest⟩ := peel rest (PureM.requireSigner _ _)
  obtain ⟨op,rest⟩ := peel rest (PureM.loadU64 _ _)
  obtain ⟨idx,rest⟩ := peel rest (PureM.loadU64 _ _)
  obtain ⟨bound,rest⟩ := checked rest
  have lt : idx < 3 := of_decide_eq_true bound
  obtain ⟨verdict,rest⟩ := peel rest (PureM.loadU64 _ _)
  obtain ⟨supported,rest⟩ := checked rest
  have tag : ReviewTag verdict := by
    simpa only [ReviewTag,Bool.or_eq_true,beq_iff_eq,or_assoc] using supported
  obtain ⟨_,rest⟩ := peel rest (PureM.requireKeyEq _ _ _)
  obtain ⟨_,rest⟩ := peel rest (digestPure _)
  obtain ⟨now,u,clock,rest⟩ := (bind_ok_iff ..).mp rest
  have current := afterClock clock sp valid
  obtain ⟨_,rest⟩ := peel rest (PureM.loadU64 _ _)
  split at rest
  · obtain ⟨_,rest⟩ := peel rest (PureM.loadU64 _ _)
    obtain ⟨_,rest⟩ := peel rest (PureM.require _ _)
    obtain ⟨_,rest⟩ := peel rest (PureM.requireKeyEq _ _ _)
    apply afterVote rest tag current
    rcases threeSlots lt with rfl | rfl | rfl <;> unfold Layout spansDisjoint <;> decide
  · obtain ⟨_,rest⟩ := peel rest (proposalPure _)
    obtain ⟨_,rest⟩ := peel rest (PureM.require _ _)
    obtain ⟨_,rest⟩ := peel rest (samePairPure _ _ _)
    obtain ⟨_,rest⟩ := peel rest (PureM.loadU64 _ _)
    split at rest
    · obtain ⟨_,rest⟩ := peel rest (PureM.require _ _)
      obtain ⟨_,rest⟩ := peel rest (challengeIndexPure _ _)
      obtain ⟨_,rest⟩ := peel rest (PureM.require _ _)
      obtain ⟨_,_,vote,copy⟩ := (bind_ok_iff ..).mp rest
      apply afterCopy copy
      · apply afterVote vote tag current
        rcases threeSlots lt with rfl | rfl | rfl <;> unfold Layout spansDisjoint <;> decide
      · rcases threeSlots lt with rfl | rfl | rfl <;> unfold spansDisjoint <;> decide
    · obtain ⟨_,rest⟩ := peel rest (PureM.require _ _)
      obtain ⟨_,rest⟩ := peel rest (PureM.loadU64 _ _)
      obtain ⟨_,rest⟩ := peel rest (PureM.require _ _)
      obtain ⟨_,rest⟩ := peel rest (PureM.requireKeyEq _ _ _)
      obtain ⟨_,rest⟩ := peel rest (challengedPure _)
      obtain ⟨_,rest⟩ := peel rest (PureM.require _ _)
      have cast : writeVote (Seal.data + reviewsOffset + idx * voteSize)
          verdict now (ix.ptr + 56) u = .ok () t := by
        split at rest
        · obtain ⟨_,tail⟩ := peel rest (alternativePure _ _ _)
          exact tail
        · exact rest
      apply afterVote cast tag current
      rcases threeSlots lt with rfl | rfl | rfl <;> unfold Layout spansDisjoint <;> decide

/-- Dispatch of an 88-byte, two-account evidence instruction. Parsing only
    identifies the input and the handler. Successful validation is derived
    from the actual entrypoint call. -/
theorem ValidReviews.evidence (valid : ValidReviews s)
    {signer : AccountView} {ix program : Ptr}
    (count : s.readU64 Seal.input = 2)
    (parsed : Input.parse2 Seal.input s = .ok (record,signer,⟨ix,88⟩,program) s)
    (sp : s.stackSp = 0x200001000)
    (ok : entrypoint Seal.input s = .ok () t) : ValidReviews t := by
  have accounts : Input.numAccounts Seal.input s = .ok 2 s := by
    simp only [Input.numAccounts,rawLoadU64,count]
  simp only [entrypoint,bind,SolanaM.bind,accounts,parsed,
    show ((2 : UInt64) == 4) = false by decide,Bool.false_eq_true,beq_self_eq_true,↓reduceIte] at ok
  exact valid.submit sp ok

/-- A trace starts at zero review tags. Only the three words relevant to
    the invariant need to survive reserialization between submissions.
    The other market fields are not constrained by this trace. -/
inductive EvidenceHistory : SvmState → Prop where
  | empty {s : SvmState} (a : s.readU64 reviewA = 0) (b : s.readU64 reviewB = 0)
      (c : s.readU64 reviewC = 0) : EvidenceHistory s
  | carry {s t : SvmState} (prior : EvidenceHistory s)
      (a : t.readU64 reviewA = s.readU64 reviewA)
      (b : t.readU64 reviewB = s.readU64 reviewB)
      (c : t.readU64 reviewC = s.readU64 reviewC) : EvidenceHistory t
  | submit {s t : SvmState} {signer : AccountView} {ix program : Ptr}
      (prior : EvidenceHistory s) (count : s.readU64 Seal.input = 2)
      (parsed : Input.parse2 Seal.input s = .ok (record,signer,⟨ix,88⟩,program) s)
      (sp : s.stackSp = 0x200001000)
      (ok : entrypoint Seal.input s = .ok () t) : EvidenceHistory t

theorem EvidenceHistory.valid (history : EvidenceHistory s) : ValidReviews s := by
  induction history with
  | empty a b c => exact validReviewsEmpty a b c
  | @carry s t _ a b c ih =>
    change Slot t reviewA ∧ Slot t reviewB ∧ Slot t reviewC
    unfold Slot
    rw [a,b,c]
    exact ih
  | submit _ count parsed sp ok ih => exact ih.evidence count parsed sp ok

end Foundra.AuraIndependentMarket.Payment
