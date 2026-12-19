import Foundra.AuraProvenanceWire
import Foundra.AuraProvenanceIndependence
import Foundra.AuraObservePayment

/-! Link the exact observation model to the V9 entrypoint. Signing paths
    here describe a particular final event. The mapping from external
    observations to their normalized, authenticated rows is explicit. -/
set_option warningAsError true
open LeanSVM LeanSVM.Verify
namespace Foundra.AuraProvenance.Payment
open AuraObserveMarket (rows ruling outcome errors Certified)
open AuraObserveMarket.Delivery (field balance wallet record)
open AuraObserveMarket.Freeze (input event command programPtr lengthPtr Valid)
open AuraObserveEvent (freeze)
open AuraProvenanceIndependence
open AuraTruthRule (winCode)

variable {s t : SvmState} {w side : UInt64} {winner : Bool} {rent minimum : Nat}
    {xs : List Seat} {p : Seat → Report} {bad : List Nat} {signed : Nat → Seat → Report → Prop}

theorem freezeEntry (count : s.readU64 input = 1) (len : s.readU64 lengthPtr = 40)
    (valid : Valid s event command programPtr) :
    AuraProvenance.entrypoint input s = freeze event command programPtr s := by
  have accounts : Input.numAccounts input s = .ok 1 s := by
    simp only [Input.numAccounts,rawLoadU64,count]
  have cursor : AccountView.nextCursor (Input.firstAccount input) s = .ok lengthPtr s := by
    apply (nextCursor_ok_iff ..).mpr
    refine ⟨rfl,?_⟩
    have first : s.readU8 (Input.firstAccount input) = ABI.nonDupMarker := valid.distinct
    have size : s.readU64 (Input.firstAccount input + ABI.accDataLenOffset) = 672 := valid.size
    rw [first,size,ite_eq_left (by simp)]
    rfl
  have skip : Input.skipAccounts lengthPtr (1-1) s = .ok lengthPtr s := by
    rw [Input.skipAccounts,dite_eq_left (by decide)]
    rfl
  have enough : SolanaM.require (decide ((1 : UInt64) >= 1)) Err.notEnoughAccountKeys s =
      .ok () s := by rfl
  have parse : Input.parse1 input s = .ok (event,⟨command,40⟩,programPtr) s := by
    simp only [Input.parse1,bind,SolanaM.bind,accounts,enough,cursor,skip,rawLoadU64,len]
    <;> rfl
  simp only [AuraProvenance.entrypoint,bind,SolanaM.bind,accounts,parse,SolanaM.require,
    show ((1 : UInt64) == 6) = false by decide, show ((1 : UInt64) == 4) = false by decide, show ((1 : UInt64) == 3) = false by decide,
    Bool.false_eq_true,
    beq_self_eq_true,↓reduceIte,SolanaM.pure]
  <;> rfl

structure Evidence (s : SvmState) (e : AccountView) (w : UInt64) (xs : List Seat)
    (p : Seat → Report) (bad : List Nat) (signed : Nat → Seat → Report → Prop) : Prop where
  roster : Provenance xs p
  paired : Paired xs p signed
  direct : Direct bad w signed
  captured : rows s e = xs.map fun a => (p a).value
  limit : (vulnerable xs bad).length ≤ 3

theorem bounded {e : AccountView} (h : Evidence s e w xs p bad signed) :
    errors (rows s e) w ≤ 3 := by
  rw [h.captured]
  exact Nat.le_trans (errorBound (dualControl h.paired h.direct)) h.limit

/-- No assumption about publication count is needed to prevent a
    mispayment, including a false tie, if the paired path bound holds. -/
theorem anyFinalize (wire : AuraObserveMarket.Wire.Finalize s)
    (sp : s.stackSp = 0x200001000) (h : Evidence s wallet w xs p bad signed)
    (valid : outcome w) (ok : entrypoint input s = .ok () t) :
    t.readU64 (field 0) = w := by
  rw [Wire.finalizeEq wire] at ok
  obtain ⟨bound,_,eq,_⟩ := AuraObserveMarket.Settlement.finalizeExact wire sp ok
  exact eq.trans (AuraObserveMarket.correct rfl valid (bounded h) bound.2.2.2)

theorem canSeal (sp : s.stackSp = 0x200001000) (count : s.readU64 input = 1)
    (len : s.readU64 lengthPtr = 40) (valid : Valid s event command programPtr)
    (late : AuraObserveMarket.word s event 88 ≤ s.slot)
    (h : Evidence s event w xs p bad signed) (real : outcome w)
    (missing : (rows s event).count 0 ≤ 2) :
    ∃ t, entrypoint input s = .ok () t ∧ Certified t event ∧ ruling t event = w ∧
      rows t event = rows s event := by
  rw [freezeEntry count len valid,← AuraObserveMarket.Freeze.entry count len valid]
  exact AuraObserveMarket.Freeze.sufficient sp count len valid late real (bounded h) missing

/-- The entire pot plus the original reserve goes to the winner. The
    other wallet only recovers its reserve. Both orders are constructed. -/
theorem bothOrders (h : AuraObserveMarket.Sequence.Ready s winner rent minimum)
    (order : side < 2) :
    ∃ a c t d u, entrypoint input s = .ok () a ∧ a.readU64 (field 0) = winCode winner ∧
      entrypoint input c = .ok () t ∧ entrypoint input d = .ok () u ∧
      AuraObserveMarket.Sequence.Receipt s a c t side winner minimum ∧
      AuraObserveMarket.Sequence.Receipt s t d u (1-side) winner minimum ∧
      rent ≤ (u.readU64 (balance record)).toNat ∧
      (u.readU64 (balance record)).toNat + (t.readU64 (balance wallet)).toNat +
        (u.readU64 (balance wallet)).toNat = (s.readU64 (balance record)).toNat := by
  obtain ⟨a,c,t,d,u,ok,out,one,two,_,_,remains,sum⟩ := AuraObserveMarket.Sequence.bothOrders h order
  exact ⟨a,c,t,d,u,(Wire.finalizeEq h.wire).trans ok,out,
    (Wire.releaseEq one.packed.wire).trans one.executed,
    (Wire.releaseEq two.packed.wire).trans two.executed,one,two,remains,sum⟩

/-- The funded ABI conditions include a frozen account. The result,
    number of agreeing observers and successful payouts are derived. -/
theorem fromProvenance (f : AuraObserveMarket.Plan.Funded s rent minimum)
    (h : Evidence s wallet (winCode winner) xs p bad signed)
    (missing : (rows s wallet).count 0 ≤ 2) (order : side < 2) :
    ∃ a c t d u, entrypoint input s = .ok () a ∧ a.readU64 (field 0) = winCode winner ∧
      entrypoint input c = .ok () t ∧ entrypoint input d = .ok () u ∧
      AuraObserveMarket.Sequence.Receipt s a c t side winner minimum ∧
      AuraObserveMarket.Sequence.Receipt s t d u (1-side) winner minimum ∧
      rent ≤ (u.readU64 (balance record)).toNat ∧
      (u.readU64 (balance record)).toNat + (t.readU64 (balance wallet)).toNat +
        (u.readU64 (balance wallet)).toNat = (s.readU64 (balance record)).toNat := by
  have real : outcome (winCode winner) := by unfold outcome; cases winner <;> decide
  have done : ruling s wallet = winCode winner :=
    AuraObserveMarket.available rfl real (bounded h) missing
  have cert : Certified s wallet :=
    ⟨f.frozen,by rw [done]; cases winner <;> decide⟩
  exact bothOrders ⟨f.wire,f.stack,f.owned,f.live,f.version,⟨f.identity,f.window,cert⟩,
    f.time,bounded h,f.fresh,f.funded,f.reserveFloor⟩ order

end Foundra.AuraProvenance.Payment
