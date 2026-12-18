import Bank

/-! Composition of the source instructions across two separate release calls.
    The environment supplies the next instruction and copies the committed
    market to the next input. No next input is required to have a successful
    return code, a particular verdict, a fresh claim or sufficient funds.
    Those facts are derived from the preceding steps. -/
set_option warningAsError true
open LeanSVM LeanSVM.Verify
namespace Foundra.AuraIndependentMarket
open Svm (rentExemptMinimum staticRentTransitionAllowed)

/-- Sharp threshold for a positive credit to an empty zero-data account. -/
theorem emptyRentIff (rent : Svm.RentSysvar) (amount : Nat) (positive : 0 < amount)
    (relax : Bool) :
    staticRentTransitionAllowed rent 0 amount 0 relax = true ↔ rentExemptMinimum rent 0 ≤ amount := by
  constructor
  · intro ok
    apply Decidable.byContradiction
    intro h
    rw [belowMinimumRejected rent amount positive (Nat.lt_of_not_ge h) relax] at ok
    contradiction
  · exact fun h => coveredTransition rent 0 amount 0 h relax

/-- When each side gets its own positive reserve back even on a loss,
    covering either possible losing wallet requires at least two minima. -/
theorem reserveLowerBound (rent : Svm.RentSysvar) (yes no : Nat) (relax : Bool)
    (hy : 0 < yes) (hn : 0 < no)
    (y : staticRentTransitionAllowed rent 0 yes 0 relax = true)
    (n : staticRentTransitionAllowed rent 0 no 0 relax = true) :
    2 * rentExemptMinimum rent 0 ≤ yes + no := by
  rw [Nat.two_mul]
  exact Nat.add_le_add ((emptyRentIff rent yes hy relax).mp y) ((emptyRentIff rent no hn relax).mp n)

namespace Payment
open AuraChallengeMarket (refundedDispute)
variable {a b c s t : SvmState} {rent : Svm.RentSysvar} {side : UInt64}

/-- Transport across instructions. The bank supplies the same escrow
    address, lamports and record data, plus one correctly addressed empty
    recipient in a fresh input buffer. No funds or markers are reset. -/
structure Repack (a b : SvmState) (side : UInt64) : Prop where
  sameKey : readPubkey b (AccountView.keyPtr record) = readPubkey a (AccountView.keyPtr record)
  sameBalance : b.readU64 (balance record) = a.readU64 (balance record)
  sameData : ∀ off : UInt64, off ≤ 944 → b.readU64 (field off) = a.readU64 (field off)
  wire : Wire b side
  owned : PublicMarket.writableOwned record programAddr recordSize b = .ok () b
  writable : b.readU8 (wallet + ABI.accIsWritableOffset) ≠ 0
  recipient : readPubkey b (AccountView.keyPtr wallet) =
    readPubkey b (AccountView.dataPtr record + recipientOffset side)
  empty : b.readU64 (balance wallet) = 0

def claim (s : SvmState) (side : UInt64) : Nat :=
  (if side == 0 then (s.readU64 (field DirectRange.yesStakeOffset)).toNat
   else (s.readU64 (field DirectRange.noStakeOffset)).toNat) + (s.readU64 (field reserveOffset)).toNat

structure Backed (s : SvmState) (rent : Svm.RentSysvar) : Prop where
  version : s.readU64 (field AuraProofMarket.versionOffset) = schemaVersion
  refund : s.readU64 (field 0) = refundedDispute
  bounded : fits s
  funded : solvent s (rentExemptMinimum rent recordSize.toNat)
  covered : rentExemptMinimum rent 0 ≤ (s.readU64 (field reserveOffset)).toNat

def RentOK (rent : Svm.RentSysvar) (b c : SvmState) : Prop :=
  ∀ relax : Bool, staticRentTransitionAllowed rent 0 (c.readU64 (balance wallet)).toNat 0 relax = true ∧
    staticRentTransitionAllowed rent (b.readU64 (balance record)).toNat
      (c.readU64 (balance record)).toNat recordSize.toNat relax = true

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

theorem Backed.step (base : Backed a rent) (v : side < 2)
    (fresh : a.readU64 (field (releasedOffset side)) = 0) (next : Repack a b side) :
    ∃ c, entrypoint Seal.input b = .ok () c ∧ RentOK rent b c ∧
      (c.readU64 (balance wallet)).toNat = claim a side ∧
      (c.readU64 (balance record)).toNat + claim a side = (a.readU64 (balance record)).toNat ∧
      c.readU64 (field (releasedOffset side)) = 1 ∧
      c.readU64 (field (releasedOffset (1-side))) = a.readU64 (field (releasedOffset (1-side))) ∧
      (∀ i, claim c i = claim a i) ∧ Backed c rent := by
  have carried : Backed b rent := by
    rcases base with ⟨hv,hr,hf,hb,hc⟩
    constructor <;> simp (disch := decide) only [solvent,due,gross,fits,next.sameBalance,next.sameData]
    all_goals assumption
  have ready : Eligible b programAddr side := by
    refine ⟨next.owned, carried.version, v, ?_, ?_, next.wire.recipient, next.writable,
      next.recipient, (next.sameData _ (markerBound side)).trans fresh⟩
    · rw [carried.refund]; decide
    · rw [carried.refund]; decide
  obtain ⟨c,value,ok,p,credit,remain,fit,_,_,allowed⟩ :=
    rentSafeRelease rent ready carried.bounded carried.funded carried.covered next.empty
  have exactCredit : (c.readU64 (balance wallet)).toNat = claim a side := by
    rw [credit,gross,carried.refund,refundExact]
    simp (disch := decide) only [claim,next.sameData]
  have amount : value.toNat = claim a side := by
    rwa [p.credit,next.empty,UInt64.toNat_zero,Nat.zero_add] at exactCredit
  refine ⟨c,next.wire.entry.trans ok,allowed,exactCredit,?_,p.marked,
    p.untouched.trans (next.sameData _ (markerBound _)),?_,versionKept p |>.trans carried.version,
    p.status.trans carried.refund,fit,remain,?_⟩
  · rw [←amount,p.debit,next.sameBalance]
  · intro i
    simp (disch := decide) only [claim,p.yesStake,p.noStake,p.reserve,next.sameData]
  · rw [p.reserve]
    exact carried.covered

/-- Premises of the three-instruction result, all before finalization. -/
structure Opening (s : SvmState) (rent : Svm.RentSysvar) : Prop where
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
  missing : AuraChallengeMarket.NoReviewQuorum Seal.data s
  yes : s.readU64 (field yesReleasedOffset) = 0
  no : s.readU64 (field noReleasedOffset) = 0
  covered : rentExemptMinimum rent 0 ≤ (s.readU64 (field reserveOffset)).toNat
  available : rentExemptMinimum rent recordSize.toNat +
    (s.readU64 (field DirectRange.yesStakeOffset)).toNat +
    (s.readU64 (field DirectRange.noStakeOffset)).toNat +
    2 * (s.readU64 (field reserveOffset)).toNat ≤ (s.readU64 (balance record)).toNat

private theorem keptWord (d : Seal.Sealed s t refundedDispute) (off : UInt64)
    (lo : Seal.input ≤ field off) (hi : (field off).toNat + 8 ≤ 2^64)
    (status : spansDisjoint Seal.flag 8 (field off) 8)
    (time : spansDisjoint Seal.closedAt 8 (field off) 8) :
    t.readU64 (field off) = s.readU64 (field off) := by
  apply readU64_eq_of_memEqRange hi
  intro x hx
  exact d.frame x (UInt64.le_trans lo (UInt64.le_iff_toNat_le.mpr hx.1))
    (not_inSpan_of_spansDisjoint status hx) (not_inSpan_of_spansDisjoint time hx)

theorem Opening.finalize (h : Opening s rent) :
    ∃ t, entrypoint Seal.input s = .ok () t ∧ Seal.Sealed s t refundedDispute ∧
      Backed t rent ∧ (∀ i, t.readU64 (field (releasedOffset i)) = 0) ∧
      (∀ i, claim t i = claim s i) := by
  obtain ⟨t,ok,d⟩ := Seal.refundFinalize h.owned h.live h.sp h.reported h.disputed h.ready h.missing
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
    simp (disch := first | decide | unfold spansDisjoint; decide) only [claim, keptWord d]

/-- For either first side, the one-account decision and both independent
    empty-wallet instructions return success on every valid successive
    serialization. Both debits are exact and both claims are consumed. -/
theorem bothOrders (h : Opening s rent) (v : side < 2) :
    ∃ t, entrypoint Seal.input s = .ok () t ∧ Seal.Sealed s t refundedDispute ∧
    ∀ b, Repack t b side →
    ∃ c, entrypoint Seal.input b = .ok () c ∧ RentOK rent b c ∧
      (c.readU64 (balance wallet)).toNat = claim s side ∧
    ∀ d, Repack c d (1-side) →
    ∃ e, entrypoint Seal.input d = .ok () e ∧ RentOK rent d e ∧
      (e.readU64 (balance wallet)).toNat = claim s (1-side) ∧
      e.readU64 (field (releasedOffset side)) = 1 ∧
      e.readU64 (field (releasedOffset (1-side))) = 1 ∧
      e.readU64 (field 0) = refundedDispute ∧
      rentExemptMinimum rent recordSize.toNat ≤ (e.readU64 (balance record)).toNat ∧
      (e.readU64 (balance record)).toNat + claim s side + claim s (1-side) =
        (s.readU64 (balance record)).toNat := by
  obtain ⟨t,ok,done,base,fresh,claims⟩ := h.finalize
  refine ⟨t,ok,done,?_⟩
  intro b first
  obtain ⟨c,ok1,rent1,paid1,debit1,taken1,free,same,base'⟩ := base.step v (fresh _) first
  refine ⟨c,ok1,rent1,paid1.trans (claims _),?_⟩
  intro d second
  obtain ⟨v',reverse⟩ := flip v
  obtain ⟨e,ok2,rent2,paid2,debit2,taken2,stays,_,last⟩ :=
    base'.step v' (free.trans (fresh _)) second
  rw [reverse] at stays
  refine ⟨e,ok2,rent2,paid2.trans ((same _).trans (claims _)),stays.trans taken1,taken2,
    last.refund,?_,?_⟩
  · have funded := last.funded
    unfold solvent at funded
    omega
  · have bal : t.readU64 (balance record) = s.readU64 (balance record) := done.escrow
    rw [claims,bal] at debit1
    rw [same,claims] at debit2
    omega

end Payment
end Foundra.AuraIndependentMarket
