import Foundra.AuraObserveSettlement

/-! A successful decision preserves all serialized input bytes except
    the wager result and its final slot. The runtime clock may use scratch
    space on the stack, which is outside the serialized account region. -/
set_option warningAsError true
open LeanSVM LeanSVM.Verify
namespace Foundra.AuraObserveMarket.Settlement
open Wire (input record wallet finalProgram)
open Delivery (balance field)

private theorem header {s u : SvmState}
    (owned : PublicMarket.writableOwned record finalProgram recordSize s = .ok () u) :
    u = s ∧ readPubkey s (AccountView.ownerPtr record) = readPubkey s finalProgram := by
  obtain ⟨_,v,checked,hw⟩ := (bind_ok_iff ..).mp owned
  obtain ⟨_,w,nondup,checked⟩ := (bind_ok_iff ..).mp checked
  obtain ⟨_,z,key,checked⟩ := (bind_ok_iff ..).mp checked
  obtain ⟨_,q,len,size⟩ := (bind_ok_iff ..).mp checked
  have unchanged := ((requireNonDup_ok_iff ..).mp nondup).2
  subst w
  have ⟨matchOwner,same⟩ := (requireKeyEq_ok_iff ..).mp key
  exact ⟨((requireWritable_ok_iff ..).mp hw).2.trans (((require_ok_iff ..).mp size).2.trans
    (((rawLoadU64_ok_iff ..).mp len).2.trans same)),matchOwner⟩

theorem ownerMatches {s : SvmState}
    (owned : PublicMarket.writableOwned record finalProgram recordSize s = .ok () s) :
    readPubkey s (AccountView.ownerPtr record) = readPubkey s finalProgram :=
  (header owned).2

theorem sealFrame {s post : SvmState} (wire : Wire.Finalize s)
    (sp : s.stackSp = 0x200001000) (ok : entrypoint input s = .ok () post) :
    ∀ x, input ≤ x → ¬ inSpan (field 0) 8 x → ¬ inSpan (field DirectRange.finalSlotOffset) 8 x →
      post.mem x = s.mem x := by
  obtain ⟨bound,ready,_,_⟩ := finalizeExact wire sp ok
  rw [wire.entry] at ok
  obtain ⟨_,initial,owned,tail⟩ := (bind_ok_iff ..).mp ok
  have eq := (header owned).1
  subst initial
  obtain ⟨_,v,live,_⟩ := (bind_ok_iff ..).mp tail
  have same : v = s := by
    simp only [requireLive,requireVersion,PublicMarket.requireStatus,AccountView.readDataU64,
      bind_ok_iff,rawLoadU64_ok_iff,require_ok_iff] at live
    grind
  subst v
  obtain ⟨u,clock,_,frame⟩ := getClockSlot_succeeds s (by rw [sp]; decide) (by rw [sp]; decide)
  have choice := decisionIff.mpr ⟨bound,rfl,rfl⟩
  unfold field at ready
  simp only [finalize,bind,SolanaM.bind,owned,live,choice,AccountView.readDataU64,rawLoadU64,
    clock,SolanaM.require,decide_eq_true_eq,ready,↓reduceIte,SolanaM.pure,AccountView.writeDataU64,
    rawStoreU64,SvmStep.ok.injEq] at ok
  obtain ⟨_,rfl⟩ := ok
  intro x lo status slot
  rw [mem_writeU64_outside_span _ _ x _ (by decide) status,
    mem_writeU64_outside_span _ _ x _ (by decide) slot]
  apply frame x
  rw [sp]
  have xl : 17179869184 ≤ x.toNat := UInt64.le_iff_toNat_le.mp lo
  intro he
  have xh : x.toNat < 8589938688 := he.2
  omega

end Foundra.AuraObserveMarket.Settlement
