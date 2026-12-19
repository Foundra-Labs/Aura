import Foundra.AuraObserveSettlement

/-! Decisive external outcomes. The relation to the true winner is explicit.
    No advisory report is assumed accurate, available, or uncontested. -/
set_option warningAsError true
open LeanSVM LeanSVM.Verify
namespace Foundra.AuraObserveMarket.Guarantee
open Wire (input record wallet event finalProgram releaseProgram)
open Delivery (balance field gross solvent fits due)
open AuraIndependentMarket (reserveOffset recipientOffset releasedOffset entitlement)
open AuraTruthRule (winCode)

/-- Only nonempty rows that disagree with the true side count as errors.
    A tie for a decisive external result is an error too. -/
def Faithful (s : SvmState) (e : AccountView) (winner : Bool) : Prop :=
  errors (rows s e) (winCode winner) ≤ 3

def pot (s : SvmState) :=
  (s.readU64 (field DirectRange.yesStakeOffset)).toNat +
  (s.readU64 (field DirectRange.noStakeOffset)).toNat

def reserve (s : SvmState) := (s.readU64 (field reserveOffset)).toNat

def winnerSide (winner : Bool) : UInt64 := if winner then 0 else 1

def prize (s : SvmState) (winner : Bool) (side : UInt64) : Nat :=
  if side = winnerSide winner then pot s else 0

variable {s t post : SvmState} {side e : UInt64} {winner : Bool} {rent minimum : Nat}

theorem rulingCorrect (truth : Faithful s e winner) (cert : Certified s e) :
    ruling s e = winCode winner :=
  correct (by rfl) (by unfold outcome; cases winner <;> decide) truth cert.2

theorem noRefund (wire : Wire.Finalize s) (sp : s.stackSp = 0x200001000)
    (truth : Faithful s wallet winner) (ok : entrypoint input s = .ok () post) :
    post.readU64 (field 0) = winCode winner ∧
    post.readU64 (field 0) ≠ AuraChallengeMarket.refundedDispute := by
  have h := Settlement.finalizeExact wire sp ok
  have status := h.2.2.1.trans (rulingCorrect truth h.1.2.2)
  exact ⟨status,by rw [status]; cases winner <;> decide⟩

/-- No result from executing the handler is assumed here. -/
theorem resolveWinner (wire : Wire.Finalize s) (sp : s.stackSp = 0x200001000)
    (owned : PublicMarket.writableOwned record finalProgram recordSize s = .ok () s)
    (live : requireLive record s = .ok () s)
    (bound : Bound s record wallet finalProgram)
    (ready : s.readU64 (field AuraChallengeMarket.resolveByOffset) ≤ s.slot)
    (truth : Faithful s wallet winner) :
    ∃ post, entrypoint input s = .ok () post ∧ post.readU64 (field 0) = winCode winner := by
  obtain ⟨p,ok,out⟩ := Settlement.finalizeAvailable wire sp owned live bound ready
  exact ⟨p,ok,out.trans (rulingCorrect truth bound.2.2)⟩

private theorem sideCases (small : side < 2) : side = 0 ∨ side = 1 := by
  have n : side.toNat < 2 := UInt64.lt_iff_toNat_lt.mp small
  simp only [← UInt64.toNat_inj,UInt64.toNat_zero,UInt64.toNat_one]
  omega

theorem entitlementExact (small : side < 2) (selected : s.readU64 (field 0) = winCode winner) :
    gross s side = prize s winner side + reserve s := by
  rcases sideCases small with rfl|rfl <;> cases winner <;>
    simp [gross,selected,winCode,entitlement,prize,reserve,pot,winnerSide,
      DirectRange.paidYes,DirectRange.paidNo]

/-- A release can only pay the full pot to the correct side. Its opponent
    recovers only the wallet reserve. This also covers nonempty wallets. -/
theorem exactPayment (wire : Wire.Release s side) (truth : Faithful s event winner)
    (ok : entrypoint input s = .ok () post) :
    s.readU64 (field 0) = winCode winner ∧
    readPubkey s (AccountView.keyPtr wallet) =
      readPubkey s (AccountView.dataPtr record + recipientOffset side) ∧
    (post.readU64 (balance wallet)).toNat =
      (s.readU64 (balance wallet)).toNat + (prize s winner side + reserve s) ∧
    (post.readU64 (balance record)).toNat + (prize s winner side + reserve s) =
      (s.readU64 (balance record)).toNat ∧
    s.readU64 (field (releasedOffset side)) = 0 ∧ post.readU64 (field (releasedOffset side)) = 1 := by
  obtain ⟨bound,status,valid,dest,fresh,spent,credit,debit⟩ := Settlement.releaseExact wire ok
  have selected := status.trans (rulingCorrect truth bound.2.2)
  rw [entitlementExact valid selected] at credit debit
  exact ⟨selected,dest,credit,debit,fresh,spent⟩

/-- Conditions on the actual serialized recipient and the sealed escrow.
    No assumption requires the event read or payment invocation to succeed. -/
structure Ready (s : SvmState) (side : UInt64) : Prop where
  wire : Wire.Release s side
  owned : PublicMarket.writableOwned record releaseProgram recordSize s = .ok () s
  version : s.readU64 (field AuraProofMarket.versionOffset) = schemaVersion
  valid : side < 2
  bound : Bound s record event releaseProgram
  sealed : s.readU64 (field 0) = ruling s event
  writable : s.readU8 (wallet + ABI.accIsWritableOffset) ≠ 0
  recipient : readPubkey s (AccountView.keyPtr wallet) =
    readPubkey s (AccountView.dataPtr record + recipientOffset side)
  fresh : s.readU64 (field (releasedOffset side)) = 0

theorem Ready.eligible (r : Ready s side) :
    Delivery.Eligible s releaseProgram side := by
  have terminal : ruling s event ≠ DirectRange.live := by
    unfold ruling resolve AuraObserveEvent.choose
    repeat' split
    all_goals decide
  exact ⟨r.owned,r.version,r.valid,by rw [r.sealed]; exact terminal,
    decisionIff.mpr ⟨r.bound,r.sealed,rfl⟩,r.wire.zero,r.wire.recipient,
    r.writable,r.recipient,r.fresh⟩

theorem deliveryAvailable (r : Ready s side) (truth : Faithful s event winner)
    (bounded : fits s) (funded : solvent s rent)
    (room : (s.readU64 (balance wallet)).toNat + (prize s winner side + reserve s) < 2^64) :
    ∃ post, entrypoint input s = .ok () post ∧
      (post.readU64 (balance wallet)).toNat =
        (s.readU64 (balance wallet)).toNat + (prize s winner side + reserve s) ∧
      solvent post rent ∧ fits post ∧ due post side = 0 ∧ due post (1-side) = due s (1-side) := by
  have price := entitlementExact r.valid (r.sealed.trans (rulingCorrect truth r.bound.2.2))
  obtain ⟨p,_,ok,paid,value,rest⟩ := Delivery.deliver r.eligible bounded funded (by rwa [price])
  refine ⟨p,by rw [r.wire.entry]; exact ok,?_,rest⟩
  rw [paid.credit,value,price]

theorem emptyDeliveryAvailable (r : Ready s side) (truth : Faithful s event winner)
    (funded : rent + (s.readU64 (field DirectRange.yesStakeOffset)).toNat +
      (s.readU64 (field DirectRange.noStakeOffset)).toNat + 2 * reserve s ≤
        (s.readU64 (balance record)).toNat)
    (empty : s.readU64 (balance wallet) = 0) (covered : minimum ≤ reserve s) :
    ∃ post, entrypoint input s = .ok () post ∧
      (post.readU64 (balance wallet)).toNat = prize s winner side + reserve s ∧
      minimum ≤ (post.readU64 (balance wallet)).toNat ∧
      post.readU64 (field (releasedOffset side)) = 1 ∧
      solvent post rent ∧ due post side = 0 ∧ due post (1-side) = due s (1-side) := by
  obtain ⟨p,ok,amt,_,rest⟩ := Delivery.emptyAtSeal r.eligible funded empty covered
  exact ⟨p,by rw [r.wire.entry]; exact ok,amt.trans
    (entitlementExact r.valid (r.sealed.trans (rulingCorrect truth r.bound.2.2))),rest⟩

end Foundra.AuraObserveMarket.Guarantee
