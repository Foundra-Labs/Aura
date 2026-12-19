import Foundra.AuraFiveWire
import Foundra.AuraObservePayment

/-! An audit at finalization cannot substitute for the two release audits.
    Prove that each fresh serialized release reconstructs every audited
    row, then compose the three guarded V11 calls in either order. -/
set_option warningAsError true
open LeanSVM LeanSVM.Verify
namespace Foundra.AuraFive.Payment
open AuraObserveMarket (rows word outcome)
open AuraObserveMarket.Delivery (field balance input wallet record event Packed moveEvent solvent due)
open AuraObserveMarket.Guarantee (reserve prize)
open AuraIndependentMarket (releasedOffset)
open AuraTruthRule (winCode)

variable {s a b c : SvmState} {side : UInt64} {winner : Bool} {rent minimum : Nat}

private theorem copiedWord (p : Packed a b c side) (off : UInt64)
    (lo : (AccountView.dataPtr event).toNat ≤ (event + (ABI.accDataOffset + off)).toNat)
    (hi : (event + (ABI.accDataOffset + off)).toNat + (8 : UInt64).toNat ≤
      (AccountView.dataPtr event).toNat + (672 : UInt64).toNat)
    (wrap : (event + (ABI.accDataOffset + off)).toNat + 8 ≤ 2^64) :
    word c event off = word b event off :=
  readU64_eq_of_memEqRange wrap (memEqRange_sub p.eventBytes lo hi)

/-- The two-account finalization view becomes a three-account release
    view. All nine ordered codes survive, including absent observations. -/
theorem sameRows (p : Packed a (moveEvent s) c side) :
    rows c event = rows s wallet := by
  change rows c event = rows (moveEvent s) event
  simp (disch := decide) only [rows,copiedWord p]

/-- For any covered decisive outcome, a valid sealed and funded release
    can pay an empty wallet. The stronger audit replaces the old
    three-error premise for this single-instruction construction. -/
theorem emptyDelivery (r : AuraObserveMarket.Guarantee.Ready s side)
    (audit : Model.accepted (rows s event) = true)
    (cover : Model.compatible (rows s event) (winCode winner) = true)
    (funded : rent + (s.readU64 (field DirectRange.yesStakeOffset)).toNat +
      (s.readU64 (field DirectRange.noStakeOffset)).toNat + 2 * reserve s ≤
        (s.readU64 (balance record)).toNat)
    (empty : s.readU64 (balance wallet) = 0) (floor : minimum ≤ reserve s) :
    ∃ post, entrypoint input s = .ok () post ∧
      (post.readU64 (balance wallet)).toNat = prize s winner side + reserve s ∧
      (post.readU64 (balance record)).toNat + (prize s winner side + reserve s) =
        (s.readU64 (balance record)).toNat ∧
      minimum ≤ (post.readU64 (balance wallet)).toNat ∧
      post.readU64 (field (releasedOffset side)) = 1 ∧
      solvent post rent ∧ due post side = 0 ∧ due post (1-side) = due s (1-side) := by
  have real : outcome (winCode winner) := by unfold outcome; cases winner <;> decide
  have status := r.sealed.trans (Model.correct audit real cover)
  have amount := AuraObserveMarket.Guarantee.entitlementExact r.valid status
  obtain ⟨post,ok,credit,debit,rest⟩ :=
    AuraObserveMarket.Delivery.emptyAtSeal r.eligible funded empty floor
  rw [amount] at credit debit
  exact ⟨post,(Wire.releaseEq r.wire audit).trans (r.wire.entry.trans ok),credit,debit,rest⟩

/-- The legacy sequence premise includes the three-error bound.
    Under this premise and the new audit, both orders succeed and
    preserve rent, with exactly one credit to each pinned recipient. -/
theorem bothOrders (h : AuraObserveMarket.Sequence.Ready s winner rent minimum)
    (audit : Model.accepted (rows s wallet) = true) (order : side < 2) :
    ∃ a c t d u, entrypoint input s = .ok () a ∧ a.readU64 (field 0) = winCode winner ∧
      entrypoint input c = .ok () t ∧ entrypoint input d = .ok () u ∧
      AuraObserveMarket.Sequence.Receipt s a c t side winner minimum ∧
      AuraObserveMarket.Sequence.Receipt s t d u (1-side) winner minimum ∧
      u.readU64 (field (releasedOffset 0)) = 1 ∧ u.readU64 (field (releasedOffset 1)) = 1 ∧
      rent ≤ (u.readU64 (balance record)).toNat ∧
      (u.readU64 (balance record)).toNat + (t.readU64 (balance wallet)).toNat +
        (u.readU64 (balance wallet)).toNat = (s.readU64 (balance record)).toNat := by
  obtain ⟨a,c,t,d,u,ok,out,one,two,rest⟩ := AuraObserveMarket.Sequence.bothOrders h order
  have first : Model.accepted (rows c event) = true := by rw [sameRows one.packed,audit]
  have second : Model.accepted (rows d event) = true := by rw [sameRows two.packed,audit]
  exact ⟨a,c,t,d,u,(Wire.finalizeEq h.wire audit).trans ok,out,
    (Wire.releaseEq one.packed.wire first).trans one.executed,
    (Wire.releaseEq two.packed.wire second).trans two.executed,one,two,rest⟩

end Foundra.AuraFive.Payment
