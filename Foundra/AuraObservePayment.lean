import Foundra.AuraObservePlan
import Foundra.AuraObserveSequence

/-! From a specified external measurement model to wallet balances. No
    verdict, quorum count, callback success or true reporter is selected
    as an input. The external premises concern capture and delivery. -/
set_option warningAsError true
open LeanSVM LeanSVM.Verify
namespace Foundra.AuraObserveMarket.Plan
open Delivery (input record wallet field balance)
open Wire (finalProgram)
open AuraIndependentMarket (releasedOffset)
open Guarantee (reserve)
open Sequence (Ready Receipt)
open AuraTruthRule (winCode)

variable {d : Fin 3} {i j : Fin 5} {ε : Nat} {x : Score} {l : List Reading}
    {s t : SvmState} {side e : UInt64} {rent minimum : Nat} {winner : Bool}

-- Captured observation codes correspond to these actual readings in
-- roster order. This is an explicit bridge assumption across the ABI.
structure Capture (s : SvmState) (e : AccountView) (l : List Reading) (x : Score)
    (ε : Nat) (d : Fin 3) : Prop where
  layout : l.map Reading.site = plan
  captured : rows s e = l.map code
  margin : Separated ε x
  calibrated : Calibrated d ε x l

theorem Capture.safe (h : Capture s e l x ε d) (done : ruling s e ≠ 0) :
    ruling s e = result x := by
  apply correct (by rfl) (resultValid x) _ done
  rw [h.captured]
  exact safePlan h.layout h.margin h.calibrated

theorem Capture.complete (h : Capture s e l x ε d) (paths : Delivered d i j l) :
    ruling s e = result x := by
  rw [ruling,h.captured]
  exact planResolves h.layout h.margin h.calibrated paths

/-- Even before the surviving paths have all delivered, settlement
    cannot pay the wrong side or refund a decisive winner. -/
theorem anyFinalize (wire : Wire.Finalize s) (sp : s.stackSp = 0x200001000)
    (h : Capture s wallet l x ε d) (ok : entrypoint input s = .ok () t) :
    t.readU64 (field 0) = result x := by
  obtain ⟨bound,_,status,_⟩ := Settlement.finalizeExact wire sp ok
  exact status.trans (h.safe bound.2.2.2)

/-- Experimental market with all ordinary funding and wire premises, and
    a frozen observation account. No condition on the tally or winner. -/
structure Funded (s : SvmState) (rent minimum : Nat) : Prop where
  wire : Wire.Finalize s
  stack : s.stackSp = 0x200001000
  owned : PublicMarket.writableOwned record finalProgram recordSize s = .ok () s
  live : s.readU64 (field 0) = DirectRange.live
  version : s.readU64 (field AuraProofMarket.versionOffset) = schemaVersion
  identity : Identity s wallet finalProgram (AccountView.dataPtr record + eventOffset)
    (AccountView.dataPtr record + rosterOffset) (AccountView.dataPtr record + AuraProofMarket.termsOffset)
  window : Window s wallet (word s record DirectRange.cutoffOffset)
    (word s record AuraChallengeMarket.resolveByOffset)
  frozen : word s wallet 8 = 1
  time : s.readU64 (field AuraChallengeMarket.resolveByOffset) ≤ s.slot
  fresh : ∀ i, s.readU64 (field (releasedOffset i)) = 0
  funded : rent + (s.readU64 (field DirectRange.yesStakeOffset)).toNat +
    (s.readU64 (field DirectRange.noStakeOffset)).toNat + 2 * reserve s ≤
      (s.readU64 (balance record)).toNat
  reserveFloor : minimum ≤ reserve s

theorem ready (f : Funded s rent minimum)
    (h : Capture s wallet l x ε d) (paths : Delivered d i j l)
    (sideWon : result x = winCode winner) : Ready s winner rent minimum := by
  have done := h.complete paths
  refine ⟨f.wire,f.stack,f.owned,f.live,f.version,⟨f.identity,f.window,f.frozen,?_⟩,
    f.time,?_,f.fresh,f.funded,f.reserveFloor⟩
  · rw [done]
    exact resultNe x
  · unfold Guarantee.Faithful
    rw [h.captured,← sideWon]
    exact safePlan h.layout h.margin h.calibrated

/-- Construct the two releases to empty wallets in either order. Each
    Receipt carries the original beneficiary, exact prize plus reserve,
    market debit, spent marker and the other side's preserved marker. -/
theorem fromMeasurements (f : Funded s rent minimum)
    (h : Capture s wallet l x ε d) (paths : Delivered d i j l)
    (sideWon : result x = winCode winner) (order : side < 2) :
    ∃ a c t b u,
      entrypoint input s = .ok () a ∧ a.readU64 (field 0) = result x ∧
      Receipt s a c t side winner minimum ∧ Receipt s t b u (1-side) winner minimum ∧
      u.readU64 (field (releasedOffset 0)) = 1 ∧ u.readU64 (field (releasedOffset 1)) = 1 ∧
      rent ≤ (u.readU64 (balance record)).toNat ∧
      (u.readU64 (balance record)).toNat + (t.readU64 (balance wallet)).toNat +
        (u.readU64 (balance wallet)).toNat = (s.readU64 (balance record)).toNat := by
  rw [sideWon]
  exact Sequence.bothOrders (ready f h paths sideWon) order

end Foundra.AuraObserveMarket.Plan
