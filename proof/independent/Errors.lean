import Sequence

/-! Wire-level acceptance and rejection results for V5. The clock syscall
    uses stack scratch, so failed finalization preserves all serialized
    account bytes, while the release guards preserve the whole source state.
    This is about the program's inputs, not transaction fees. -/
set_option warningAsError true
open LeanSVM LeanSVM.Verify

namespace Foundra.AuraIndependentMarket
namespace Seal
open AuraChallengeMarket (Disputed NoReviewQuorum ReviewQuorum refundedDispute)

structure Command (s : SvmState) : Prop where
  count : s.readU64 input = 1
  full : s.readU8 record = ABI.nonDupMarker
  size : s.readU64 (record + ABI.accDataLenOffset) = recordSize
  len : s.readU64 instructionLength = 8
  op : s.readU64 instruction = 3
  owned : PublicMarket.writableOwned record programId recordSize s = .ok () s

variable {s : SvmState}

theorem Command.entry (h : Command s) :
    entrypoint input s = finalize record programId s :=
  oneAccount h.count h.full h.size h.len h.op

/-- Before either required deadline has been reached, no decision, payment
    or account-data change can occur, regardless of any review quorum. -/
theorem disputedBeforeDeadline (h : Command s)
    (live : requireLive record s = .ok () s) (sp : s.stackSp = 0x200001000)
    (disputed : Disputed data s)
    (early : s.slot < s.readU64 (data + DirectRange.resolveByOffset) ∨
      s.slot < s.readU64 (data + AuraChallengeMarket.resolveByOffset)) :
    ∃ u, entrypoint input s = .err PositionTrading.outsideTradingWindow u ∧
      SolanaM.runEntry (entrypoint input) s = (PositionTrading.outsideTradingWindow, u) ∧
      ∀ x, input ≤ x → u.mem x = s.mem x := by
  obtain ⟨u, clock, _, frame⟩ := getClockSlot_succeeds s (by rw [sp]; decide)
    (by rw [sp]; decide)
  have kept (x : Ptr) (lo : input ≤ x) : u.mem x = s.mem x := by
    apply frame x
    rw [sp]
    have xl : 17179869184 ≤ x.toNat := UInt64.le_iff_toNat_le.mp lo
    intro he
    have xh : x.toNat < 8589938688 := he.2
    omega
  have same (p : Ptr) (lo : input ≤ p) (hi : p.toNat + 8 ≤ 2^64) :
      u.readU64 p = s.readU64 p := by
    apply readU64_eq_of_memEqRange hi
    intro x hx
    exact kept x (UInt64.le_trans lo (UInt64.le_iff_toNat_le.mpr hx.1))
  have reject : AuraChallengeMarket.closeStatus data s.slot u =
      .err PositionTrading.outsideTradingWindow u := by
    rcases early with tooSoon | tooSoon
    · have e := UInt64.not_le.mpr tooSoon
      simp (disch := decide) [AuraChallengeMarket.closeStatus, loadU64, rawLoadU64, bind,
        SolanaM.bind, SolanaM.require, SolanaM.fail, same, e]
    · apply AuraChallengeMarket.disputeEarly
      · simp (disch := decide) only [Disputed, same]
        exact disputed
      · rwa [same _ (by decide) (by decide)]
  have err : entrypoint input s = .err PositionTrading.outsideTradingWindow u := by
    rw [h.entry]
    simp only [finalize, bind, SolanaM.bind, h.owned, live, clock,
      show AccountView.dataPtr record = data from rfl, reject]
  exact ⟨u,err,by rw [SolanaM.runEntry,err],kept⟩

/-- A reporter cannot substitute the original proposal for the review result.
    Every successful wire decision is characterized by its slot and exact
    review pairs. Unsupported verdicts are not silently treated as validated. -/
theorem disputedEntryIff (h : Command s) (live : requireLive record s = .ok () s)
    (sp : s.stackSp = 0x200001000) (disputed : Disputed data s) (status : UInt64) :
    (∃ post, entrypoint input s = .ok () post ∧ post.readU64 flag = status) ↔
    s.readU64 (data + DirectRange.resolveByOffset) ≤ s.slot ∧
    s.readU64 (data + AuraChallengeMarket.resolveByOffset) ≤ s.slot ∧
    ((NoReviewQuorum data s ∧ status = refundedDispute) ∨
      ∃ digest, ReviewQuorum data s status digest) := by
  constructor
  · rintro ⟨post,ok,decision⟩
    have onTime : ¬ (s.slot < s.readU64 (data + DirectRange.resolveByOffset) ∨
        s.slot < s.readU64 (data + AuraChallengeMarket.resolveByOffset)) := by
      intro early
      obtain ⟨_,err,_⟩ := disputedBeforeDeadline h live sp disputed early
      rw [err] at ok
      contradiction
    have reported := UInt64.not_lt.mp (not_or.mp onTime).1
    have ready := UInt64.not_lt.mp (not_or.mp onTime).2
    obtain ⟨v,reviews⟩ := AuraChallengeMarket.reviewTotal data s
    have close := AuraChallengeMarket.disputedCloseUsesReviews data s.slot v s
      reported disputed.read reviews
    rw [ite_eq_left ready] at close
    have chosen := ((AuraChallengeMarket.disputeStatusIff disputed).mp close).2.2.2
    obtain ⟨_,success,result⟩ := disputedFinalize h.owned live sp reported disputed ready chosen
    rw [h.entry,success] at ok
    cases ok
    rw [←decision,result.result]
    exact ⟨reported,ready,chosen⟩
  · rintro ⟨reported,ready,chosen⟩
    obtain ⟨post,success,result⟩ := disputedFinalize h.owned live sp reported disputed ready chosen
    exact ⟨post,h.entry.trans success,result.result⟩

/-- Any successful disputed decision other than the missing-pair refund
    identifies a unique review pair, including all 32 bytes of its digest. -/
theorem uniqueReview (h : Command s) (live : requireLive record s = .ok () s)
    (sp : s.stackSp = 0x200001000) (disputed : Disputed data s)
    {post : SvmState} (ok : entrypoint input s = .ok () post)
    (decisive : post.readU64 flag ≠ refundedDispute) :
    ∃ digest, ReviewQuorum data s (post.readU64 flag) digest ∧
      ∀ v d, ReviewQuorum data s v d → v = post.readU64 flag ∧ d = digest := by
  obtain ⟨_,_,missing | ⟨digest,pair⟩⟩ :=
    (disputedEntryIff h live sp disputed (post.readU64 flag)).mp ⟨post,ok,rfl⟩
  · exact (decisive missing.2).elim
  · refine ⟨digest,pair,?_⟩
    intro v d other
    exact Prod.mk.inj (AuraProofMarket.conflictingQuorumsImpossible other pair)

/-- A second command against a terminal record fails before touching the clock. -/
theorem repeatFinalize (h : Command s)
    (version : s.readU64 (record + (ABI.accDataOffset + AuraProofMarket.versionOffset)) = schemaVersion)
    (terminal : s.readU64 flag ≠ DirectRange.live) :
    SolanaM.runEntry (entrypoint input) s = (Err.invalidAccountData,s) := by
  simp only [flag,UInt64.add_zero] at terminal
  rw [SolanaM.runEntry,h.entry]
  simp [finalize,requireLive,requireVersion,PublicMarket.requireStatus,h.owned,bind,SolanaM.bind,
    AccountView.readDataU64,rawLoadU64,version,SolanaM.require,terminal,SolanaM.fail,SolanaM.pure]

end Seal

namespace Payment
variable {s : SvmState} {side : UInt64}

/-- Only side 0 and side 1 can name a payment. -/
theorem invalidSide (w : Wire s side)
    (owned : PublicMarket.writableOwned record programAddr recordSize s = .ok () s)
    (version : s.readU64 (field AuraProofMarket.versionOffset) = schemaVersion)
    (invalid : ¬ side < 2) :
    SolanaM.runEntry (entrypoint Seal.input) s = (Err.invalidInstructionData,s) := by
  unfold field at version
  rw [SolanaM.runEntry,w.entry]
  simp [release,bind,SolanaM.bind,owned,requireVersion,AccountView.readDataU64,rawLoadU64,
    version,SolanaM.require,SolanaM.pure,invalid,SolanaM.fail]

/-- A live market cannot pay either side, even to a writable wallet. -/
theorem earlyRelease (w : Wire s side)
    (owned : PublicMarket.writableOwned record programAddr recordSize s = .ok () s)
    (version : s.readU64 (field AuraProofMarket.versionOffset) = schemaVersion)
    (v : side < 2) (live : s.readU64 (field 0) = DirectRange.live) :
    SolanaM.runEntry (entrypoint Seal.input) s = (Err.invalidAccountData,s) := by
  unfold field at version live
  rw [SolanaM.runEntry,w.entry]
  simp only [release,bind,SolanaM.bind,owned,requireVersion,AccountView.readDataU64,rawLoadU64,
    version,live,SolanaM.require,beq_self_eq_true,SolanaM.pure,decide_eq_true_eq,v,↓reduceIte,
    show decide (DirectRange.paidYes ≤ DirectRange.live) = false by decide,
    Bool.false_and, Bool.false_eq_true,SolanaM.fail]
  <;> rfl

structure Addressable (s : SvmState) (side : UInt64) : Prop where
  wire : Wire s side
  owned : PublicMarket.writableOwned record programAddr recordSize s = .ok () s
  version : s.readU64 (field AuraProofMarket.versionOffset) = schemaVersion
  valid : side < 2
  decided : DirectRange.paidYes ≤ s.readU64 (field 0)
  bound : s.readU64 (field 0) ≤ AuraChallengeMarket.refundedDispute
  writable : s.readU8 (wallet + ABI.accIsWritableOffset) ≠ 0

/-- A substituted recipient fails before any money or receipt can change. -/
theorem wrongRecipient (h : Addressable s side)
    (wrong : readPubkey s (AccountView.keyPtr wallet) ≠
      readPubkey s (AccountView.dataPtr record + recipientOffset side)) :
    SolanaM.runEntry (entrypoint Seal.input) s = (Err.invalidArgument,s) := by
  have addr : requireKeyEq (AccountView.keyPtr wallet) (AccountView.dataPtr record + recipientOffset side)
      Err.invalidArgument s = .err Err.invalidArgument s := by
    have test := (pubkeyEq_ok_iff (AccountView.keyPtr wallet)
      (AccountView.dataPtr record + recipientOffset side) false s s).mpr ⟨by simp [wrong],rfl⟩
    simp [requireKeyEq,bind,SolanaM.bind,test,SolanaM.require,SolanaM.fail]
  have nondup : AccountView.requireNonDup wallet Err.invalidAccountData s = .ok () s :=
    (requireNonDup_ok_iff ..).mpr ⟨h.wire.recipient,rfl⟩
  have write : AccountView.requireWritable wallet Err.invalidAccountData s = .ok () s :=
    (requireWritable_ok_iff ..).mpr ⟨h.writable,rfl⟩
  have version := h.version
  have lower := h.decided
  have upper := h.bound
  unfold field at version lower upper
  rw [SolanaM.runEntry,h.wire.entry]
  simp only [release, bind, SolanaM.bind, h.owned, requireVersion,
    AccountView.readDataU64, rawLoadU64, version, SolanaM.require, beq_self_eq_true,
    SolanaM.pure, decide_eq_true_eq, h.valid, lower, upper, Bool.and_eq_true,
    and_self, ↓reduceIte, nondup, write, addr]

/-- Replaying a consumed receipt cannot transfer funds. Even an empty
    escrow or an almost-full destination cannot change the error path. -/
theorem repeatRelease (h : Addressable s side)
    (recipient : readPubkey s (AccountView.keyPtr wallet) =
      readPubkey s (AccountView.dataPtr record + recipientOffset side))
    (bounded : fits s) (used : s.readU64 (field (releasedOffset side)) ≠ 0) :
    SolanaM.runEntry (entrypoint Seal.input) s = (Err.invalidAccountData,s) := by
  obtain ⟨value,priced,_⟩ := paymentExact s (s.readU64 (field 0)) side _ _ _ bounded
  have rejected : payOnce record wallet (releasedOffset side) value s =
      .err Err.invalidAccountData s := by
    unfold field at used
    simp [payOnce,AccountView.readDataU64,rawLoadU64,bind,SolanaM.bind,
      used,SolanaM.require,SolanaM.fail]
  have nondup : AccountView.requireNonDup wallet Err.invalidAccountData s = .ok () s :=
    (requireNonDup_ok_iff ..).mpr ⟨h.wire.recipient,rfl⟩
  have write : AccountView.requireWritable wallet Err.invalidAccountData s = .ok () s :=
    (requireWritable_ok_iff ..).mpr ⟨h.writable,rfl⟩
  have addr := (requireKeyEq_ok_iff _ _ Err.invalidArgument s s).mpr ⟨recipient,rfl⟩
  have version := h.version
  have lower := h.decided
  have upper := h.bound
  unfold field at version lower upper priced
  rw [SolanaM.runEntry,h.wire.entry]
  simp only [release, bind, SolanaM.bind, h.owned, requireVersion,
    AccountView.readDataU64, rawLoadU64, version, SolanaM.require, beq_self_eq_true,
    SolanaM.pure, decide_eq_true_eq, h.valid, lower, upper, Bool.and_eq_true,
    and_self, ↓reduceIte, nondup, write, addr, priced, rejected]

end Payment
end Foundra.AuraIndependentMarket
