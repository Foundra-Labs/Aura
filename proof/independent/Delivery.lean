import Ledger

/-! Releasing to a zero-data wallet with any starting balance. The two calls
    can have different fee payers. Only the selected balance needs room for
    the credit. Explicitly relate the source result to committed balances
    when the model receives those outputs in a successful transaction. -/
set_option warningAsError true
open LeanSVM LeanSVM.Verify
namespace Foundra.AuraIndependentMarket.Payment
open Svm (staticRentTransitionAllowed rentExemptMinimum)

variable {a b c s : SvmState} {rent : Svm.RentSysvar} {side status : UInt64}

def rentPass (rent : Svm.RentSysvar) (s t : SvmState) : Prop :=
  ∀ relax : Bool,
    staticRentTransitionAllowed rent (s.readU64 (balance wallet)).toNat
      (t.readU64 (balance wallet)).toNat 0 relax = true ∧
    staticRentTransitionAllowed rent (s.readU64 (balance record)).toNat
      (t.readU64 (balance record)).toNat recordSize.toNat relax = true

/-- Neither the previous wallet rent state nor the counterparty is a premise. -/
theorem anyStartingBalance (wire : Wire s side) (h : Eligible s programAddr side)
    (backing : FundedResult s rent status)
    (room : (s.readU64 (balance wallet)).toNat + award s status side < 2^64) :
    ∃ t amount, entrypoint Seal.input s = .ok () t ∧
      Paid s t (releasedOffset side) (releasedOffset (1-side)) amount ∧
      amount.toNat = gross s side ∧
      (t.readU64 (balance wallet)).toNat = (s.readU64 (balance wallet)).toNat + award s status side ∧
      solvent t (rentExemptMinimum rent recordSize.toNat) ∧ fits t ∧
      due t side = 0 ∧ due t (1-side) = due s (1-side) ∧ rentPass rent s t := by
  have price : gross s side = award s status side := by rw [gross,backing.result,award]
  obtain ⟨t,amount,ok,p,exactPrice,safe,fit,used,intact⟩ :=
    deliver h backing.bounded backing.funded (by rwa [price])
  have credit := p.credit
  rw [exactPrice,price] at credit
  refine ⟨t,amount,wire.entry.trans ok,p,exactPrice,credit,safe,fit,used,intact,fun mode => ⟨?_,?_⟩⟩
  · apply coveredTransition
    rw [credit]
    exact Nat.le_trans backing.covered (Nat.le_trans (reserveFloor ..) (Nat.le_add_left ..))
  · apply coveredTransition
    unfold solvent at safe
    omega

/-- A handoff between release instructions. The escrow data and balance are
    preserved. The next wallet can have a wholly different starting balance. -/
structure Transport (a b : SvmState) (side : UInt64) : Prop where
  key : readPubkey b (AccountView.keyPtr record) = readPubkey a (AccountView.keyPtr record)
  funds : b.readU64 (balance record) = a.readU64 (balance record)
  data : ∀ off : UInt64, off ≤ 944 → b.readU64 (field off) = a.readU64 (field off)
  wire : Wire b side
  owned : PublicMarket.writableOwned record programAddr recordSize b = .ok () b
  writable : b.readU8 (wallet + ABI.accIsWritableOffset) ≠ 0
  recipient : readPubkey b (AccountView.keyPtr wallet) =
    readPubkey b (AccountView.dataPtr record + recipientOffset side)

private theorem markerLimit (i : UInt64) : releasedOffset i ≤ 944 := by
  unfold releasedOffset
  split <;> decide

private theorem paidVersion {amount : UInt64}
    (p : Paid b c (releasedOffset side) (releasedOffset (1-side)) amount) :
    c.readU64 (field AuraProofMarket.versionOffset) = b.readU64 (field AuraProofMarket.versionOffset) := by
  apply readU64_eq_of_memEqRange (by decide)
  intro x hx
  apply p.frame x
  · apply not_inSpan_of_spansDisjoint _ hx
    unfold releasedOffset
    split <;> unfold spansDisjoint <;> decide
  · exact not_inSpan_of_spansDisjoint (by unfold spansDisjoint; decide) hx
  · exact not_inSpan_of_spansDisjoint (by unfold spansDisjoint; decide) hx

theorem Transport.step (w : Transport a b side) (base : FundedResult a rent status)
    (terminal : DirectRange.paidYes ≤ status ∧ status ≤ AuraChallengeMarket.refundedDispute)
    (v : side < 2) (fresh : a.readU64 (field (releasedOffset side)) = 0)
    (room : (b.readU64 (balance wallet)).toNat + award a status side < 2^64) :
    ∃ c, entrypoint Seal.input b = .ok () c ∧ rentPass rent b c ∧
      (c.readU64 (balance wallet)).toNat = (b.readU64 (balance wallet)).toNat + award a status side ∧
      (c.readU64 (balance record)).toNat + award a status side = (a.readU64 (balance record)).toNat ∧
      c.readU64 (field (releasedOffset side)) = 1 ∧
      c.readU64 (field (releasedOffset (1-side))) = a.readU64 (field (releasedOffset (1-side))) ∧
      (∀ i, award c status i = award a status i) ∧ FundedResult c rent status := by
  have carried : FundedResult b rent status := by
    rcases base with ⟨hv,hr,hf,hb,hc⟩
    constructor <;> simp (disch := decide) only [solvent,due,gross,fits,w.funds,w.data]
    all_goals assumption
  have ready : Eligible b programAddr side :=
    ⟨w.owned,carried.version,v,carried.result.symm ▸ terminal.1,
      carried.result.symm ▸ terminal.2,w.wire.recipient,w.writable,w.recipient,
      (w.data _ (markerLimit _)).trans fresh⟩
  have same : award b status side = award a status side := by
    simp (disch := decide) only [award,w.data]
  obtain ⟨c,amount,ok,p,price,credit,safe,fit,_,_,allowed⟩ :=
    anyStartingBalance w.wire ready carried (by rwa [same])
  rw [same] at credit
  have exactPrice : amount.toNat = award a status side := by
    rw [price,gross,carried.result,←same,award]
  refine ⟨c,ok,allowed,credit,?_,p.marked,p.untouched.trans (w.data _ (markerLimit _)),?_,
    (paidVersion p).trans carried.version,p.status.trans carried.result,fit,safe,?_⟩
  · rw [←exactPrice,p.debit,w.funds]
  · intro i
    simp (disch := decide) only [award,p.yesStake,p.noStake,p.reserve,w.data]
  · rw [p.reserve]
    exact carried.covered

/-- Both orders with independently quantified wallet balances, including
    mixed empty/nonempty cases. All terms and credits refer to the original
    pre-finalization record. The two room bounds are ordinary UInt64 bounds. -/
theorem settleAnyBalances (h : Dispute s rent) (v : side < 2) :
    ∃ t, entrypoint Seal.input s = .ok () t ∧ Seal.Sealed s t (outcome s) ∧
    ∀ b, Transport t b side →
      (b.readU64 (balance wallet)).toNat + award s (outcome s) side < 2^64 →
    ∃ c, entrypoint Seal.input b = .ok () c ∧ rentPass rent b c ∧
      (c.readU64 (balance wallet)).toNat = (b.readU64 (balance wallet)).toNat + award s (outcome s) side ∧
    ∀ d, Transport c d (1-side) →
      (d.readU64 (balance wallet)).toNat + award s (outcome s) (1-side) < 2^64 →
    ∃ e, entrypoint Seal.input d = .ok () e ∧ rentPass rent d e ∧
      (e.readU64 (balance wallet)).toNat = (d.readU64 (balance wallet)).toNat + award s (outcome s) (1-side) ∧
      e.readU64 (field (releasedOffset side)) = 1 ∧
      e.readU64 (field (releasedOffset (1-side))) = 1 ∧
      e.readU64 (field 0) = outcome s ∧
      rentExemptMinimum rent recordSize.toNat ≤ (e.readU64 (balance record)).toNat ∧
      (e.readU64 (balance record)).toNat + award s (outcome s) side + award s (outcome s) (1-side) =
        (s.readU64 (balance record)).toNat := by
  obtain ⟨t,ok,done,base,fresh,claims⟩ := h.finalize
  refine ⟨t,ok,done,?_⟩
  intro b first room
  have terminal := outcomeBounds h.valid
  obtain ⟨c,ok1,rent1,paid1,debit1,taken1,free,same,base'⟩ :=
    first.step base terminal v (fresh _) (by rwa [claims])
  rw [claims] at paid1
  refine ⟨c,ok1,rent1,paid1,?_⟩
  intro d second room'
  have hv : side.toNat < 2 := UInt64.lt_iff_toNat_lt.mp v
  have cases : side = 0 ∨ side = 1 := by
    simp only [← UInt64.toNat_inj,UInt64.toNat_zero,UInt64.toNat_one]
    omega
  have flip : 1 - side < 2 ∧ 1 - (1 - side) = side := by
    rcases cases with rfl | rfl <;> decide
  obtain ⟨e,ok2,rent2,paid2,debit2,taken2,stays,_,last⟩ :=
    second.step base' terminal flip.1 (free.trans (fresh _)) (by rwa [same,claims])
  rw [flip.2] at stays
  rw [same,claims] at paid2
  refine ⟨e,ok2,rent2,paid2,stays.trans taken1,taken2,last.result,?_,?_⟩
  · have funded := last.funded
    unfold solvent at funded
    omega
  · have bal : t.readU64 (balance record) = s.readU64 (balance record) := done.escrow
    rw [claims,bal] at debit1
    rw [same,claims] at debit2
    omega

end Foundra.AuraIndependentMarket.Payment
