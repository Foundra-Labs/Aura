import Foundra.AuraIndependentMarket
import Foundra.AuraDisputeVerdict
import LeanSVM.Verify.Specs

set_option warningAsError true
open LeanSVM LeanSVM.Verify

namespace Foundra.AuraIndependentMarket.Seal
open AuraChallengeMarket (Disputed NoReviewQuorum ReviewQuorum refundedDispute)

abbrev input : Ptr := 0x400000000
abbrev record : AccountView := input + 8
abbrev data := AccountView.dataPtr record
abbrev balance := record + ABI.accLamportsOffset
abbrev closedAt := record + (ABI.accDataOffset + DirectRange.finalSlotOffset)
abbrev flag := record + (ABI.accDataOffset + 0)

/-- All serialized bytes outside the outcome and final slot are preserved.
    In particular, both parties' addresses and payout flags survive sealing. -/
structure Sealed (s post : SvmState) (status : UInt64) : Prop where
  result : post.readU64 flag = status
  slot : post.readU64 closedAt = s.slot
  escrow : post.readU64 balance = s.readU64 balance
  frame : ∀ p : Ptr, input ≤ p → ¬ inSpan flag 8 p → ¬ inSpan closedAt 8 p →
    post.mem p = s.mem p

/-- Only the record is required. The market clock and recorded review pairs
    determine the result, independently of the state of either recipient. -/
theorem disputedFinalize {s : SvmState} {program : Ptr} {status : UInt64}
    (owned : PublicMarket.writableOwned record program recordSize s = .ok () s)
    (live : requireLive record s = .ok () s)
    (sp : s.stackSp = 0x200001000)
    (reported : s.readU64 (data + DirectRange.resolveByOffset) ≤ s.slot)
    (disputed : Disputed data s)
    (ready : s.readU64 (data + AuraChallengeMarket.resolveByOffset) ≤ s.slot)
    (decision : (NoReviewQuorum data s ∧ status = refundedDispute) ∨
      ∃ digest, ReviewQuorum data s status digest) :
    ∃ post, finalize record program s = .ok () post ∧ Sealed s post status := by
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
  have disputed' : Disputed data u := by
    simp (disch := decide) only [Disputed, same]
    exact disputed
  have choice : AuraChallengeMarket.closeStatus data s.slot u = .ok status u := by
    apply (AuraChallengeMarket.disputeStatusIff disputed').mpr
    refine ⟨by rwa [same _ (by decide) (by decide)], by rwa [same _ (by decide) (by decide)],
      rfl, ?_⟩
    simp (disch := decide) only [NoReviewQuorum, ReviewQuorum, AuraProofMarket.reportAt,
      readPubkey, same]
    exact decision
  let post := (u.writeU64 closedAt s.slot).writeU64 flag status
  refine ⟨post, ?_, ?_⟩
  · simp only [finalize, bind, SolanaM.bind, owned, live, clock, show AccountView.dataPtr record = data from rfl,
      choice, AccountView.writeDataU64, rawStoreU64]
    <;> rfl
  · unfold post
    constructor
    · exact readU64_writeU64_same' ..
    · rw [readU64_writeU64_disjoint_span _ _ _ _ (by decide) (by decide)
        (by unfold spansDisjoint; decide), readU64_writeU64_same']
    · repeat rw [readU64_writeU64_disjoint_span _ _ _ _ (by decide) (by decide)
        (by unfold spansDisjoint; decide)]
      exact same _ (by decide) (by decide)
    · intro p lo outside time
      rw [mem_writeU64_outside_span _ _ _ _ (by decide) outside,
        mem_writeU64_outside_span _ _ _ _ (by decide) time, kept p lo]

theorem refundFinalize {s : SvmState} {program : Ptr}
    (owned : PublicMarket.writableOwned record program recordSize s = .ok () s)
    (live : requireLive record s = .ok () s)
    (sp : s.stackSp = 0x200001000)
    (reported : s.readU64 (data + DirectRange.resolveByOffset) ≤ s.slot)
    (disputed : Disputed data s)
    (ready : s.readU64 (data + AuraChallengeMarket.resolveByOffset) ≤ s.slot)
    (missing : NoReviewQuorum data s) :
    ∃ post, finalize record program s = .ok () post ∧ Sealed s post refundedDispute :=
  disputedFinalize owned live sp reported disputed ready (.inl ⟨missing, rfl⟩)

/-- Any nonlive result, including the unresolved dispute refund, forecloses
    a second successful finalize regardless of the program pointer. -/
theorem Sealed.noSecondFinalize {s post : SvmState} {status : UInt64}
    (done : Sealed s post status) (terminal : status ≠ DirectRange.live)
    (program : Ptr) (after : SvmState) :
    finalize record program post ≠ .ok () after := by
  intro again
  obtain ⟨_,u,owned,tail⟩ := (bind_ok_iff ..).mp again
  have same : u = post := by
    obtain ⟨_, v, checked, hw⟩ := (bind_ok_iff ..).mp owned
    obtain ⟨_, w, nondup, checked⟩ := (bind_ok_iff ..).mp checked
    obtain ⟨_, x, key, checked⟩ := (bind_ok_iff ..).mp checked
    obtain ⟨_, z, len, size⟩ := (bind_ok_iff ..).mp checked
    exact ((requireWritable_ok_iff ..).mp hw).2.trans (((require_ok_iff ..).mp size).2.trans
      (((rawLoadU64_ok_iff ..).mp len).2.trans (((requireKeyEq_ok_iff ..).mp key).2.trans
        ((requireNonDup_ok_iff ..).mp nondup).2)))
  subst u
  obtain ⟨_,v,live,_⟩ := (bind_ok_iff ..).mp tail
  simp only [requireLive, requireVersion, PublicMarket.requireStatus, AccountView.readDataU64, bind_ok_iff,
    rawLoadU64_ok_iff, require_ok_iff, beq_iff_eq] at live
  obtain ⟨_,_,⟨_,_,⟨_,rfl⟩,_,rfl⟩,_,_,⟨rfl,rfl⟩,eq,_⟩ := live
  exact terminal (done.result.symm.trans eq)

abbrev instructionLength := record + 11288
abbrev instruction := instructionLength + 8
abbrev programId := instruction + 8

/-- The actual one-account wire layout reaches finalize without either
    beneficiary, a signer flag, or a relayer role among the instruction accounts. -/
theorem oneAccount {s : SvmState}
    (count : s.readU64 input = 1)
    (full : s.readU8 record = ABI.nonDupMarker)
    (size : s.readU64 (record + ABI.accDataLenOffset) = recordSize)
    (len : s.readU64 instructionLength = 8)
    (op : s.readU64 instruction = 3) :
    entrypoint input s = finalize record programId s := by
  have accounts : Input.numAccounts input s = .ok 1 s := by
    simp only [Input.numAccounts, rawLoadU64, count]
  have cursor : AccountView.nextCursor (Input.firstAccount input) s = .ok instructionLength s := by
    apply (nextCursor_ok_iff ..).mpr
    refine ⟨rfl, ?_⟩
    rw [show Input.firstAccount input = record by rfl, full, size]
    decide
  have skip : Input.skipAccounts instructionLength (1 - 1) s = .ok instructionLength s := by
    rw [Input.skipAccounts, dite_eq_left (by decide)]
    rfl
  have enough : SolanaM.require (decide ((1 : UInt64) >= 1)) Err.notEnoughAccountKeys s =
      .ok () s := by rfl
  have parse : Input.parse1 input s =
      .ok (record, ⟨instruction, 8⟩, programId) s := by
    simp only [Input.parse1, bind, SolanaM.bind, accounts, enough, cursor, skip, rawLoadU64, len]
    <;> rfl
  have command : loadU64 instruction 0 s = .ok 3 s := by
    simp only [loadU64, rawLoadU64, UInt64.add_zero, op]
  simp only [entrypoint, bind, SolanaM.bind, accounts, parse, SolanaM.require, show ((1 : UInt64) == 4) = false by decide,
    show ((1 : UInt64) == 2) = false by decide, Bool.false_eq_true,
    beq_self_eq_true, ↓reduceIte, SolanaM.pure, command]
  <;> rfl

end Foundra.AuraIndependentMarket.Seal
