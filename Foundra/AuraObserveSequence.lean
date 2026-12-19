import Foundra.AuraObserveGuarantee
import Foundra.AuraObserveRepack
import Foundra.AuraObserveSeal

/-! From a live funded dispute to both empty-wallet instructions, with
    no successful call, review count or candidate as an input hypothesis. -/
set_option warningAsError true
open LeanSVM LeanSVM.Verify
namespace Foundra.AuraObserveMarket.Sequence
open Delivery
open Wire (finalProgram releaseProgram)
open AuraIndependentMarket (reserveOffset releasedOffset recipientOffset)
open AuraTruthRule (winCode)
open Guarantee (Faithful pot reserve prize winnerSide)

variable {s a b c t : SvmState} {side : UInt64} {rent minimum : Nat} {winner : Bool}

private abbrev Same (a t : SvmState) (p n : UInt64) := memEqRange t.mem a.mem p n

/-- The original owner, parties and immutable terms survive a step.
    Skip status, the terminal slot and the two claim markers. -/
private def Stable (a t : SvmState) : Prop :=
  Same a t (AccountView.keyPtr record) 64 ∧ Same a t (field 8) 40 ∧
  Same a t (field 56) 880 ∧ Same a t (field 952) 232

private theorem trans (h : Stable a b) (k : Stable b t) : Stable a t :=
  ⟨fun x hx => (k.1 x hx).trans (h.1 x hx),fun x hx => (k.2.1 x hx).trans (h.2.1 x hx),
    fun x hx => (k.2.2.1 x hx).trans (h.2.2.1 x hx),
    fun x hx => (k.2.2.2 x hx).trans (h.2.2.2 x hx)⟩

private theorem stableRead (h : Stable a t) (p n : UInt64)
    (region : (AccountView.keyPtr record).toNat ≤ p.toNat ∧ p.toNat + n.toNat ≤ (balance record).toNat ∨
      (field 8).toNat ≤ p.toNat ∧ p.toNat + n.toNat ≤ (field 48).toNat ∨
      (field 56).toNat ≤ p.toNat ∧ p.toNat + n.toNat ≤ (field 936).toNat ∨
      (field 952).toNat ≤ p.toNat ∧ p.toNat + n.toNat ≤ (field 1184).toNat) :
    Same a t p n := by
  intro x hx
  rcases region with r | r | r | r
  · apply h.1 x
    change 17179869200 ≤ x.toNat ∧ x.toNat < 17179869264
    unfold inSpan at hx
    change 17179869200 ≤ p.toNat ∧ p.toNat + n.toNat ≤ 17179869264 at r
    omega
  · apply h.2.1 x
    change 17179869288 ≤ x.toNat ∧ x.toNat < 17179869328
    unfold inSpan at hx
    change 17179869288 ≤ p.toNat ∧ p.toNat + n.toNat ≤ 17179869328 at r
    omega
  · apply h.2.2.1 x
    change 17179869336 ≤ x.toNat ∧ x.toNat < 17179870216
    unfold inSpan at hx
    change 17179869336 ≤ p.toNat ∧ p.toNat + n.toNat ≤ 17179870216 at r
    omega
  · apply h.2.2.2 x
    change 17179870232 ≤ x.toNat ∧ x.toNat < 17179870464
    unfold inSpan at hx
    change 17179870232 ≤ p.toNat ∧ p.toNat + n.toNat ≤ 17179870464 at r
    omega

private theorem stablePacked (p : Packed a b c side) : Stable a c := by
  refine ⟨p.header,?_,?_,?_⟩
  all_goals exact memEqRange_sub p.recordBytes (by decide) (by decide)

private theorem stablePay {amount : UInt64} (small : side < 2)
    (paid : Paid a t (releasedOffset side) (releasedOffset (1-side)) amount) :
    Stable a t := by
  have bound : side.toNat < 2 := UInt64.lt_iff_toNat_lt.mp small
  have sides : side = 0 ∨ side = 1 := by
    simp only [← UInt64.toNat_inj,UInt64.toNat_zero,UInt64.toNat_one]
    omega
  rcases sides with rfl | rfl <;> refine ⟨?_,?_,?_,?_⟩
  all_goals
    intro x hx
    apply paid.frame x
  all_goals exact not_inSpan_of_spansDisjoint (by unfold spansDisjoint; decide) hx

private theorem stableSeal (wire : Wire.Finalize s) (sp : s.stackSp = 0x200001000)
    (ok : entrypoint input s = .ok () t) : Stable s t := by
  refine ⟨?_,?_,?_,?_⟩
  all_goals
    intro x hx
    apply Settlement.sealFrame wire sp ok x
    · exact UInt64.le_trans (by decide) (UInt64.le_iff_toNat_le.mpr hx.1)
  all_goals exact not_inSpan_of_spansDisjoint (by unfold spansDisjoint; decide) hx

private theorem pinnedAfter (stable : Stable a t) (pin : Pinned a b) : Pinned t b := by
  obtain ⟨owner,key,auth,terms,version,window,time⟩ := pin
  refine ⟨owner.trans ?_,key.trans ?_,auth.trans ?_,terms.trans ?_,version,?_,time⟩
  · exact (readPubkey_eq_of_memEqRange (by decide) (stableRead stable _ _ (by decide))).symm
  · exact (readPubkey_eq_of_memEqRange (by decide) (stableRead stable _ _ (by decide))).symm
  · exact (readPubkey_eq_of_memEqRange (by decide) (stableRead stable _ _ (by decide))).symm
  · exact (readPubkey_eq_of_memEqRange (by decide) (stableRead stable _ _ (by decide))).symm
  · refine ⟨window.1.trans ?_,window.2.1.trans ?_,window.2.2⟩
    all_goals exact (readU64_eq_of_memEqRange (by decide) (stableRead stable _ _ (by decide))).symm

private theorem stableValues (h : Stable s t) :
    t.readU64 (field AuraProofMarket.versionOffset) = s.readU64 (field AuraProofMarket.versionOffset) ∧
    t.readU64 (field DirectRange.yesStakeOffset) = s.readU64 (field DirectRange.yesStakeOffset) ∧
    t.readU64 (field DirectRange.noStakeOffset) = s.readU64 (field DirectRange.noStakeOffset) ∧
    t.readU64 (field reserveOffset) = s.readU64 (field reserveOffset) := by
  refine ⟨?_,?_,?_,?_⟩
  all_goals exact readU64_eq_of_memEqRange (by decide) (stableRead h _ _ (by decide))

private theorem marker (side : UInt64) : releasedOffset side ≤ 1176 := by
  unfold releasedOffset
  split <;> decide

private theorem repackSolvent (p : Packed a b c side) (backed : solvent a rent) :
    solvent c rent := by
  simp (disch := decide) only [solvent,due,gross,p.sameBalance,p.sameData]
  exact backed

/-- A completed instruction, exposing the actual serialized call and the
    credit to the original party. The wallet starts at zero. -/
structure Receipt (original previous source result : SvmState) (side : UInt64)
    (winner : Bool) (minimum : Nat) : Prop where
  packed : Packed previous (moveEvent original) source side
  selected : readPubkey source (AccountView.keyPtr wallet) =
    readPubkey original (AccountView.dataPtr record + recipientOffset side)
  executed : entrypoint input source = .ok () result
  amount : (result.readU64 (balance wallet)).toNat = prize original winner side + reserve original
  covered : minimum ≤ (result.readU64 (balance wallet)).toNat
  debit : (result.readU64 (balance record)).toNat + (result.readU64 (balance wallet)).toNat =
    (previous.readU64 (balance record)).toNat
  consumed : result.readU64 (field (releasedOffset side)) = 1
  preserved : result.readU64 (field (releasedOffset (1-side))) =
    previous.readU64 (field (releasedOffset (1-side)))

private structure Active (s a : SvmState) (winner : Bool) (rent : Nat) : Prop where
  unchanged : Stable s a
  selected : a.readU64 (field 0) = winCode winner
  backed : solvent a rent
  width : fits a

/-- No signature from any observer or either bettor is required for the
    decision and payments once the event contains the locked certificate. -/
structure Ready (s : SvmState) (winner : Bool) (rent minimum : Nat) : Prop where
  wire : Wire.Finalize s
  stack : s.stackSp = 0x200001000
  owned : PublicMarket.writableOwned record finalProgram recordSize s = .ok () s
  live : s.readU64 (field 0) = DirectRange.live
  version : s.readU64 (field AuraProofMarket.versionOffset) = schemaVersion
  bound : Bound s record wallet finalProgram
  time : s.readU64 (field AuraChallengeMarket.resolveByOffset) ≤ s.slot
  truth : Faithful s wallet winner
  fresh : ∀ i, s.readU64 (field (releasedOffset i)) = 0
  funded : rent + (s.readU64 (field DirectRange.yesStakeOffset)).toNat +
    (s.readU64 (field DirectRange.noStakeOffset)).toNat + 2 * reserve s ≤
      (s.readU64 (balance record)).toNat
  reserveFloor : minimum ≤ reserve s

private theorem next (h : Ready s winner rent minimum) (pre : Active s a winner rent)
    (small : side < 2) (fresh : a.readU64 (field (releasedOffset side)) = 0) :
    ∃ c t, Receipt s a c t side winner minimum ∧ Active s t winner rent := by
  let c := repackInput a (moveEvent s) side
  have p : Packed a (moveEvent s) c side := repack a (moveEvent s) side
  have origin := trans pre.unchanged (stablePacked p)
  obtain ⟨version,yes,no,res⟩ := stableValues origin
  have selected := (p.sameData 0 (by decide)).trans pre.selected
  have pin := pinFinal h.bound (Settlement.ownerMatches h.owned)
  have ready : Guarantee.Ready c side :=
    ⟨p.wire,p.owned,version.trans h.version,small,p.bound (pinnedAfter pre.unchanged pin),
      selected.trans ((p.rulingEq.trans (moveRuling s)).trans (Guarantee.rulingCorrect h.truth h.bound.2.2)).symm,
      p.writable,p.recipient,(p.sameData _ (marker side)).trans fresh⟩
  have width : fits c := by
    simp only [fits,yes,no,res]
    have aWidth := pre.width
    obtain ⟨_,ay,an,ar⟩ := stableValues pre.unchanged
    rwa [fits,ay,an,ar] at aWidth
  have floor : minimum ≤ (c.readU64 (field reserveOffset)).toNat := by
    rw [res]
    exact h.reserveFloor
  obtain ⟨t,v,ok,paid,price,covered,_,backed,bounded,_⟩ :=
    emptyDelivery ready.eligible width (repackSolvent p pre.backed) p.empty floor
  have original : readPubkey c (AccountView.keyPtr wallet) =
      readPubkey s (AccountView.dataPtr record + recipientOffset side) := by
    refine p.recipient.trans ?_
    unfold recipientOffset
    split <;> exact readPubkey_eq_of_memEqRange (by decide) (stableRead origin _ _ (by decide))
  refine ⟨c,t,⟨p,original,by rw [p.wire.entry]; exact ok,?_,covered,?_,paid.marked,
    paid.untouched.trans (p.sameData _ (marker _))⟩,
    trans origin (stablePay small paid),paid.status.trans selected,backed,bounded⟩
  · rw [price,Guarantee.entitlementExact small selected]
    simp only [prize,pot,reserve,yes,no,res]
  · rw [paid.credit,p.empty,UInt64.toNat_zero,Nat.zero_add,paid.debit,p.sameBalance]

private theorem start (h : Ready s winner rent minimum) :
    ∃ a, entrypoint input s = .ok () a ∧ Active s a winner rent ∧
      (∀ i, a.readU64 (field (releasedOffset i)) = 0) ∧
      a.readU64 (balance record) = s.readU64 (balance record) := by
  have live : requireLive record s = .ok () s := by
    have v := h.version
    have l := h.live
    unfold field at v l
    simp only [requireLive,requireVersion,PublicMarket.requireStatus,AccountView.readDataU64,
      rawLoadU64,bind,SolanaM.bind,v,l,SolanaM.require,beq_self_eq_true,↓reduceIte,SolanaM.pure]
  obtain ⟨a,ok,selected⟩ := Guarantee.resolveWinner h.wire h.stack h.owned live h.bound h.time h.truth
  have stable := stableSeal h.wire h.stack ok
  have frame := Settlement.sealFrame h.wire h.stack ok
  have same (p : UInt64) (lo : input ≤ p) (hi : p.toNat + 8 ≤ 2^64)
      (f : spansDisjoint (field 0) 8 p 8)
      (g : spansDisjoint (field DirectRange.finalSlotOffset) 8 p 8) :
      a.readU64 p = s.readU64 p := by
    apply readU64_eq_of_memEqRange hi
    intro x hx
    exact frame x (UInt64.le_trans lo (UInt64.le_iff_toNat_le.mpr hx.1))
      (not_inSpan_of_spansDisjoint f hx) (not_inSpan_of_spansDisjoint g hx)
  have balanceEq := same (balance record) (by decide) (by decide)
    (by unfold spansDisjoint; decide) (by unfold spansDisjoint; decide)
  obtain ⟨_,yes,no,res⟩ := stableValues stable
  have enough : rent + (a.readU64 (field DirectRange.yesStakeOffset)).toNat +
      (a.readU64 (field DirectRange.noStakeOffset)).toNat + 2 * reserve a ≤
      (a.readU64 (balance record)).toNat := by
    rw [balanceEq,yes,no,reserve,res]
    exact h.funded
  have funds := fundedAtSeal enough
  refine ⟨a,ok,⟨stable,selected,funds.1,funds.2⟩,?_,balanceEq⟩
  intro i
  refine Eq.trans ?_ (h.fresh i)
  unfold releasedOffset
  split <;> exact same _ (by decide) (by decide)
    (by unfold spansDisjoint; decide) (by unfold spansDisjoint; decide)

/-- The two inputs carry copies of the event present at finalization.
    Each step supplies the market output of the previous instruction.
    Both wallet owners are nonsigners, and both wallets start at zero. -/
theorem bothOrders (h : Ready s winner rent minimum) (order : side < 2) :
    ∃ a c t d u,
      entrypoint input s = .ok () a ∧ a.readU64 (field 0) = winCode winner ∧
      Receipt s a c t side winner minimum ∧ Receipt s t d u (1-side) winner minimum ∧
      u.readU64 (field (releasedOffset 0)) = 1 ∧ u.readU64 (field (releasedOffset 1)) = 1 ∧
      rent ≤ (u.readU64 (balance record)).toNat ∧
      (u.readU64 (balance record)).toNat + (t.readU64 (balance wallet)).toNat +
        (u.readU64 (balance wallet)).toNat = (s.readU64 (balance record)).toNat := by
  obtain ⟨a,sealedOk,active,fresh,bal⟩ := start h
  obtain ⟨c,t,one,more⟩ := next h active order (fresh side)
  have sides : side = 0 ∨ side = 1 := by
    have lim : side.toNat < 2 := UInt64.lt_iff_toNat_lt.mp order
    simp only [← UInt64.toNat_inj,UInt64.toNat_zero,UInt64.toNat_one]
    omega
  have other : 1-side < 2 := by rcases sides with rfl|rfl <;> decide
  obtain ⟨d,u,two,done⟩ := next h more other (one.preserved.trans (fresh _))
  refine ⟨a,c,t,d,u,sealedOk,active.selected,one,two,?_,?_,?_,?_⟩
  · rcases sides with rfl|rfl
    · exact two.preserved.trans one.consumed
    · exact two.consumed
  · rcases sides with rfl|rfl
    · exact two.consumed
    · exact two.preserved.trans one.consumed
  · have remaining := done.backed
    unfold solvent at remaining
    omega
  · have x := one.debit
    have y := two.debit
    rw [bal] at x
    omega

end Foundra.AuraObserveMarket.Sequence
