import Foundra.AuraChallengeMarket

set_option warningAsError true
open LeanSVM

namespace Foundra.AuraChallengeMarket

open AuraProofMarket (voteSize reportAt HasQuorum acceptedVerdict)

/-- Any occupied challenge slot puts the record into dispute. -/
def Disputed (data : Ptr) (s : SvmState) : Prop :=
  let first := data + challengesOffset
  s.readU64 first ≠ 0 ∨ s.readU64 (first + challengeSize) ≠ 0 ∨
    s.readU64 (first + 2 * challengeSize) ≠ 0

/-- Two of the three review slots agree on a nonempty verdict and all 32 digest bytes. -/
def ReviewQuorum (data : Ptr) (s : SvmState) (verdict : UInt64) (digest : Verify.Pubkey) : Prop :=
  let first := data + reviewsOffset
  HasQuorum (reportAt s first) (reportAt s (first + voteSize))
    (reportAt s (first + voteSize + voteSize)) (verdict, digest)

def NoReviewQuorum (data : Ptr) (s : SvmState) : Prop :=
  ¬ ∃ verdict digest, ReviewQuorum data s verdict digest

variable {data : Ptr} {now verdict : UInt64} {s : SvmState}

theorem Disputed.read (h : Disputed data s) :
    challenged (data + challengesOffset) s = .ok true s := by
  simp [challenged, loadU64, rawLoadU64, bind, SolanaM.bind, pure, SolanaM.pure, or_assoc]
  exact h

theorem ReviewQuorum.nonzero {digest : Verify.Pubkey}
    (h : ReviewQuorum data s verdict digest) : verdict ≠ 0 := by
  have ne {p : Ptr} (r : reportAt s p = some (verdict, digest)) : verdict ≠ 0 := by
    simp only [reportAt] at r
    split at r
    · contradiction
    · rename_i nz
      have e : s.readU64 p = verdict := congrArg Prod.fst (Option.some.inj r)
      exact e ▸ nz
  rcases h with h | h | h <;> exact ne h.1

theorem reviewTotal (data : Ptr) (s : SvmState) :
    ∃ v, acceptedVerdict (data + reviewsOffset) s = .ok v s := by
  have total (first second : Ptr) :
      ∃ v, AuraProofMarket.matchingVerdict first second s = .ok v s :=
    ⟨_, AuraProofMarket.matchingVerdictReadsExactPair _ _ _⟩
  let a := data + reviewsOffset
  let b := a + voteSize
  let c := b + voteSize
  obtain ⟨_, ab⟩ := total a b
  obtain ⟨_, ac⟩ := total a c
  dsimp only [c, b, a] at ab ac
  simp only [acceptedVerdict, bind, SolanaM.bind, ab]
  split
  · exact ⟨_, rfl⟩
  · simp only [SolanaM.bind, ac]
    split
    · exact ⟨_, rfl⟩
    · exact total b c

theorem noReviewQuorumIff :
    NoReviewQuorum data s ↔ acceptedVerdict (data + reviewsOffset) s = .ok 0 s := by
  constructor
  · intro h
    obtain ⟨v, r⟩ := reviewTotal data s
    by_cases eq : v = 0
    · rwa [eq] at r
    obtain ⟨digest, pair⟩ := (AuraProofMarket.acceptedVerdictExactlyQuorum _ _ _ eq).mp r
    exact (h ⟨v, digest, pair⟩).elim
  · intro r
    rintro ⟨v, digest, pair⟩
    have hr := (AuraProofMarket.acceptedVerdictExactlyQuorum _ _ _ pair.nonzero).mpr ⟨digest, pair⟩
    rw [r] at hr
    cases hr
    exact pair.nonzero rfl

/-- At the resolution slot itself, a disputed record with no matching review pair
    must select the refund, whatever the publishers originally reported. -/
theorem disputeRefund (reported : s.readU64 (data + DirectRange.resolveByOffset) ≤ now)
    (disputed : Disputed data s) (ready : s.readU64 (data + resolveByOffset) ≤ now)
    (missing : NoReviewQuorum data s) :
    closeStatus data now s = .ok refundedDispute s := by
  rw [disputedCloseUsesReviews _ _ _ _ reported disputed.read (noReviewQuorumIff.mp missing),
    ite_eq_left ready]
  rfl

/-- The resolution decision survives the clock's scratch writes, provided
    all full input words are unchanged. The record is the first account. -/
theorem refundAfterClock {u : SvmState}
    (h : ∀ p : Ptr, 0x400000000 ≤ p → p.toNat + 8 ≤ 2^64 → u.readU64 p = s.readU64 p)
    (reported : s.readU64 (0x400000060 + DirectRange.resolveByOffset) ≤ s.slot)
    (disputed : Disputed 0x400000060 s)
    (ready : s.readU64 (0x400000060 + resolveByOffset) ≤ s.slot)
    (missing : NoReviewQuorum 0x400000060 s) :
    closeStatus 0x400000060 s.slot u = .ok refundedDispute u := by
  apply disputeRefund
  · rwa [h _ (by decide) (by decide)]
  · simp (disch := decide) only [Disputed, h]
    exact disputed
  · rwa [h _ (by decide) (by decide)]
  · simp (disch := decide) only [NoReviewQuorum, ReviewQuorum, reportAt, Verify.readPubkey, h]
    exact missing

/-- A dispute cannot close before the resolution slot, even if two
    reviewers have already agreed. Both early exits preserve the state. -/
theorem disputeEarly (disputed : Disputed data s)
    (early : now < s.readU64 (data + resolveByOffset)) :
    closeStatus data now s = .err PositionTrading.outsideTradingWindow s := by
  by_cases reported : s.readU64 (data + DirectRange.resolveByOffset) ≤ now
  · obtain ⟨v, reviewed⟩ := reviewTotal data s
    rw [disputedCloseUsesReviews _ _ _ _ reported disputed.read reviewed,
      ite_eq_right (UInt64.not_le.mpr early)]
  · simp [closeStatus, loadU64, rawLoadU64, bind, SolanaM.bind, SolanaM.require,
      reported, SolanaM.fail]

/-- Complete success characterization for a disputed record, including
    the caller-visible output state. This statement also covers arbitrary
    raw review bytes, without assuming that submit validated them. -/
theorem disputeStatusIff {out : SvmState} (disputed : Disputed data s) :
    closeStatus data now s = .ok verdict out ↔
      s.readU64 (data + DirectRange.resolveByOffset) ≤ now ∧
      s.readU64 (data + resolveByOffset) ≤ now ∧ out = s ∧
      ((NoReviewQuorum data s ∧ verdict = refundedDispute) ∨
        ∃ digest, ReviewQuorum data s verdict digest) := by
  constructor
  · intro ok
    have reported : s.readU64 (data + DirectRange.resolveByOffset) ≤ now := by
      apply Decidable.byContradiction
      intro late
      simp [closeStatus, loadU64, rawLoadU64, bind, SolanaM.bind, SolanaM.require,
        late, SolanaM.fail] at ok
    have ready : s.readU64 (data + resolveByOffset) ≤ now := by
      apply Decidable.byContradiction
      intro late
      rw [disputeEarly disputed (UInt64.not_le.mp late)] at ok
      contradiction
    obtain ⟨v, reviewed⟩ := reviewTotal data s
    rw [disputedCloseUsesReviews _ _ _ _ reported disputed.read reviewed, ite_eq_left ready] at ok
    cases ok
    refine ⟨reported, ready, rfl, ?_⟩
    by_cases zero : v = 0
    · subst v
      exact .inl ⟨noReviewQuorumIff.mpr reviewed, rfl⟩
    · rw [reviewStatus, ite_eq_right (by simpa using zero : ¬ (v == 0) = true)]
      exact .inr ((AuraProofMarket.acceptedVerdictExactlyQuorum _ _ _ zero).mp reviewed)
  · rintro ⟨reported, ready, rfl, ⟨missing, rfl⟩ | ⟨digest, pair⟩⟩
    · exact disputeRefund reported disputed ready missing
    · have reviewed := (AuraProofMarket.acceptedVerdictExactlyQuorum _ _ _ pair.nonzero).mpr
        ⟨digest, pair⟩
      rw [disputedCloseUsesReviews _ _ _ _ reported disputed.read reviewed,
        ite_eq_left ready, reviewStatus, ite_eq_right (by simpa using pair.nonzero : ¬ (verdict == 0) = true)]

/-- A winner on either side requires the exact review pair. -/
theorem disputedWinnerNeedsQuorum {out : SvmState} (disputed : Disputed data s)
    (ok : closeStatus data now s = .ok verdict out)
    (winner : verdict = DirectRange.paidYes ∨ verdict = DirectRange.paidNo) :
    ∃ digest, ReviewQuorum data s verdict digest := by
  obtain ⟨_, _, _, refund | quorum⟩ := (disputeStatusIff disputed).mp ok
  · rw [refund.2] at winner
    exact (show ¬ (refundedDispute = DirectRange.paidYes ∨
      refundedDispute = DirectRange.paidNo) by decide).elim winner
  · exact quorum

end Foundra.AuraChallengeMarket
