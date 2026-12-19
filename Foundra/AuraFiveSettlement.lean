import Foundra.AuraFiveWire
import Foundra.AuraProvenanceSubmission
import Foundra.AuraProvenanceAdmission

/-! Tie the audit of a particular signed event to successful V11 calls.
    If the audit fails, every supported path below returns the initial
    state, even if a caller presents a stale lock or a final status. -/
set_option warningAsError true
open LeanSVM LeanSVM.Verify
namespace Foundra.AuraFive.Settlement
open AuraObserveMarket (rows word resolve ruling outcome Certified)
open AuraObserveMarket.Delivery (field balance gross)
open AuraObserveMarket.Wire (input record wallet event Finalize Release)
open AuraObserveMarket.Guarantee (prize reserve)
open AuraProvenanceIndependence
open AuraIndependentMarket (releasedOffset recipientOffset)
open AuraTruthRule (winCode)

variable {s post : SvmState} {e : AccountView} {w side : UInt64} {winner : Bool}
    {xs : List Seat} {p : Seat → Report} {bad : List Nat} {signed : Nat → Seat → Report → Prop}

structure Covered (s : SvmState) (e : AccountView) (w : UInt64) (xs : List Seat)
    (p : Seat → Report) (bad : List Nat) (signed : Nat → Seat → Report → Prop) : Prop where
  roster : Provenance xs p
  paired : Paired xs p signed
  direct : Direct bad w signed
  captured : rows s e = xs.map fun a => (p a).value
  risk : Model.scope (vulnerable xs bad) = true
  real : outcome w

theorem Covered.compatible (h : Covered s e w xs p bad signed) :
    Model.compatible (rows s e) w = true := by
  rw [h.captured]
  exact Model.permittedCompatible h.roster.toRoster h.real (dualControl h.paired h.direct) h.risk

theorem approved (h : Roster xs) (captured : rows s e = xs.map fun a => (p a).value) :
    Model.accepted (rows s e) = true ↔
      AuraProvenance.Audit.approve xs (fun a => (p a).value) (Model.risks xs) (ruling s e) = true := by
  rw [ruling,captured,Model.auditIff h]

theorem rejectFinalize (wire : Finalize s)
    (deny : Model.accepted (rows s wallet) = false) :
    entrypoint input s = .err Err.invalidAccountData s := by
  rw [Wire.finalizeEntry wire,deny]
  rfl

theorem rejectRelease (wire : Release s side)
    (deny : Model.accepted (rows s event) = false) :
    entrypoint input s = .err Err.invalidAccountData s := by
  rw [Wire.releaseEntry wire,deny]
  rfl

theorem finalizeCorrect (wire : Finalize s) (sp : s.stackSp = 0x200001000)
    (h : Covered s wallet w xs p bad signed) (ok : entrypoint input s = .ok () post) :
    post.readU64 (field 0) = w ∧
      AuraProvenance.Audit.approve xs (fun a => (p a).value) (Model.risks xs) w = true := by
  obtain ⟨audit,run⟩ := (Wire.finalizeIff wire).mp ok
  have eq : ruling s wallet = w := Model.correct audit h.real h.compatible
  have status := (AuraObserveMarket.Settlement.finalizeExact wire sp run).2.2.1
  exact ⟨status.trans eq,eq ▸ (approved h.roster.toRoster h.captured).mp audit⟩

/-- This also covers a legitimate tie. A false refund and the wrong
    winner are both ruled out whenever the true outcome is covered. -/
theorem releaseCorrect (wire : Release s side)
    (h : Covered s event w xs p bad signed) (ok : entrypoint input s = .ok () post) :
    s.readU64 (field 0) = w ∧ side < 2 ∧
    readPubkey s (AccountView.keyPtr wallet) =
      readPubkey s (AccountView.dataPtr record + recipientOffset side) ∧
    s.readU64 (field (releasedOffset side)) = 0 ∧ post.readU64 (field (releasedOffset side)) = 1 ∧
    (post.readU64 (balance wallet)).toNat = (s.readU64 (balance wallet)).toNat + gross s side ∧
    (post.readU64 (balance record)).toNat + gross s side = (s.readU64 (balance record)).toNat := by
  obtain ⟨audit,run⟩ := (Wire.releaseIff wire).mp ok
  have ⟨_,status,effect⟩ := AuraObserveMarket.Settlement.releaseExact wire run
  exact ⟨status.trans (Model.correct audit h.real h.compatible),effect⟩

theorem exactPayment (wire : Release s side)
    (h : Covered s event (winCode winner) xs p bad signed)
    (ok : entrypoint input s = .ok () post) :
    (post.readU64 (balance wallet)).toNat =
      (s.readU64 (balance wallet)).toNat + (prize s winner side + reserve s) ∧
    (post.readU64 (balance record)).toNat + (prize s winner side + reserve s) =
      (s.readU64 (balance record)).toNat := by
  obtain ⟨status,small,_,_,_,credit,debit⟩ := releaseCorrect wire h ok
  rw [AuraObserveMarket.Guarantee.entitlementExact small status] at credit debit
  exact ⟨credit,debit⟩

section Lock
open AuraObserveMarket.Freeze (lengthPtr Valid command programPtr)
local notation "ev" => AuraObserveMarket.Freeze.event

theorem rejectFreeze (count : s.readU64 input = 1) (len : s.readU64 lengthPtr = 40)
    (valid : Valid s ev command programPtr) (deny : Model.accepted (rows s ev) = false) :
    entrypoint input s = .err Err.invalidAccountData s := by
  rw [Wire.freezeEntry count len valid,deny]
  rfl

theorem freezeIff (sp : s.stackSp = 0x200001000) (count : s.readU64 input = 1)
    (len : s.readU64 lengthPtr = 40) (valid : Valid s ev command programPtr) :
    (∃ t, entrypoint input s = .ok () t) ↔
      Model.accepted (rows s ev) = true ∧ word s ev 88 ≤ s.slot := by
  rw [Wire.freezeEntry count len valid]
  cases h : Model.accepted (rows s ev)
  · simp
  rw [ite_eq_left rfl]
  constructor
  · rintro ⟨_,run⟩
    exact ⟨rfl,((AuraObserveMarket.Freeze.freezeIff sp).mp run).2.2.1⟩
  · rintro ⟨_,late⟩
    have nonzero : ruling s ev ≠ 0 := by
      simp only [Model.accepted,Bool.and_eq_true,bne_iff_ne] at h
      exact h.1.1.1
    exact AuraObserveMarket.Freeze.canFreeze sp valid nonzero late

theorem freezeCorrect (sp : s.stackSp = 0x200001000) (count : s.readU64 input = 1)
    (len : s.readU64 lengthPtr = 40) (valid : Valid s ev command programPtr)
    (h : Covered s ev w xs p bad signed) (ok : entrypoint input s = .ok () post) :
    Certified post ev ∧ rows post ev = rows s ev ∧ ruling post ev = w := by
  have pass := ((freezeIff sp count len valid).mp ⟨post,ok⟩).1
  rw [Wire.freezeEntry count len valid,ite_eq_left pass] at ok
  obtain ⟨cert,kept,eq⟩ := AuraObserveMarket.Freeze.locked sp ok
  exact ⟨cert,kept,eq.trans (Model.correct pass h.real h.compatible)⟩

end Lock

/-- Six misled seats spread over all three groups are out of scope.
    A real Yes result is then compatible with the hidden world but
    excluded by the policy, which would permit the false No verdict. -/
theorem outsideModel :
    Model.accepted [3,3,2,3,3,2,3,3,2] = true ∧
    Model.compatible [3,3,2,3,3,2,3,3,2] 2 = false ∧
    resolve [3,3,2,3,3,2,3,3,2] = 3 := by decide

end Foundra.AuraFive.Settlement
