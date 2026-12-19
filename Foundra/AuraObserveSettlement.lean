import Foundra.AuraObserveDecision
import Foundra.AuraObserveWire
import Foundra.AuraObserveDelivery

/-! V8 source entrypoint verification. A real-world claim must separately
    establish which ordered score the committed event actually represents. -/
set_option warningAsError true
open LeanSVM LeanSVM.Verify
namespace Foundra.AuraObserveMarket.Settlement
open Wire (input record wallet event finalProgram releaseProgram)
open Delivery (balance field gross)
open AuraIndependentMarket (payment payOnce reserveOffset releasedOffset recipientOffset entitlement)

variable {s u post : SvmState} {status side program : UInt64}

private theorem ownedKept
    (owned : PublicMarket.writableOwned record program recordSize s = .ok () u) : u = s := by
  obtain ⟨_,v,checked,hw⟩ := (bind_ok_iff ..).mp owned
  obtain ⟨_,w,nondup,checked⟩ := (bind_ok_iff ..).mp checked
  obtain ⟨_,z,key,checked⟩ := (bind_ok_iff ..).mp checked
  obtain ⟨_,q,len,size⟩ := (bind_ok_iff ..).mp checked
  exact ((requireWritable_ok_iff ..).mp hw).2.trans (((require_ok_iff ..).mp size).2.trans
    (((rawLoadU64_ok_iff ..).mp len).2.trans (((requireKeyEq_ok_iff ..).mp key).2.trans
      ((requireNonDup_ok_iff ..).mp nondup).2)))

/-- Every successful finalization uses the bound event. Its result is
    fixed by the recorded score even if every advisory input disagrees. -/
theorem finalizeExact (wire : Wire.Finalize s) (sp : s.stackSp = 0x200001000)
    (ok : entrypoint input s = .ok () post) :
    Bound s record wallet finalProgram ∧
    s.readU64 (field AuraChallengeMarket.resolveByOffset) ≤ s.slot ∧
    post.readU64 (field 0) = ruling s wallet ∧
    post.readU64 (field DirectRange.finalSlotOffset) = s.slot := by
  rw [wire.entry] at ok
  obtain ⟨_,initial,owned,tail⟩ := (bind_ok_iff ..).mp ok
  have eq := ownedKept owned
  subst initial
  obtain ⟨_,v,live,t1⟩ := (bind_ok_iff ..).mp tail
  simp only [requireLive,requireVersion,PublicMarket.requireStatus,AccountView.readDataU64,
    bind_ok_iff,rawLoadU64_ok_iff,require_ok_iff] at live
  have same : v = s := by grind
  subst v
  obtain ⟨result,mid,resolved,t2⟩ := (bind_ok_iff ..).mp t1
  have ⟨bound,equal,eq⟩ := decisionIff.mp resolved
  subst mid result
  obtain ⟨deadline,next,read,t3⟩ := (bind_ok_iff ..).mp t2
  have ⟨value,eq⟩ := (rawLoadU64_ok_iff ..).mp read
  subst next deadline
  obtain ⟨now,z,clock,t4⟩ := (bind_ok_iff ..).mp t3
  obtain ⟨actual,_,_⟩ := getClockSlot_ok_spec now s z (by rw [sp]; decide) (by rw [sp]; decide) clock
  subst now
  obtain ⟨_,q,gate,t5⟩ := (bind_ok_iff ..).mp t4
  have ⟨late,eq⟩ := (require_ok_iff ..).mp gate
  subst q
  simp only [AccountView.writeDataU64,bind,SolanaM.bind,rawStoreU64,SvmStep.ok.injEq] at t5
  obtain ⟨_,rfl⟩ := t5
  refine ⟨bound,of_decide_eq_true late,readU64_writeU64_same' ..,?_⟩
  rw [readU64_writeU64_disjoint_span _ _ _ _ (by decide) (by decide)
    (by unfold spansDisjoint; decide),readU64_writeU64_same']

theorem finalizeAvailable (wire : Wire.Finalize s) (sp : s.stackSp = 0x200001000)
    (owned : PublicMarket.writableOwned record finalProgram recordSize s = .ok () s)
    (live : requireLive record s = .ok () s)
    (bound : Bound s record wallet finalProgram)
    (ready : s.readU64 (field AuraChallengeMarket.resolveByOffset) ≤ s.slot) :
    ∃ post, entrypoint input s = .ok () post ∧ post.readU64 (field 0) = ruling s wallet := by
  obtain ⟨u,clock,_,_⟩ := getClockSlot_succeeds s (by rw [sp]; decide) (by rw [sp]; decide)
  have choice := decisionIff.mpr ⟨bound,rfl,rfl⟩
  let post := (u.writeU64 (field DirectRange.finalSlotOffset) s.slot).writeU64 (field 0) (ruling s wallet)
  refine ⟨post,?_,readU64_writeU64_same' ..⟩
  rw [wire.entry]
  unfold field at ready
  simp only [finalize,bind,SolanaM.bind,owned,live,choice,AccountView.readDataU64,rawLoadU64,
    clock,SolanaM.require,decide_eq_true_eq,ready,↓reduceIte,SolanaM.pure,AccountView.writeDataU64,
    rawStoreU64]
  <;> rfl

theorem refundExactly (wire : Wire.Finalize s) (sp : s.stackSp = 0x200001000)
    (ok : entrypoint input s = .ok () post) :
    post.readU64 (field 0) = AuraChallengeMarket.refundedDispute ↔
      4 ≤ (rows s wallet).count AuraChallengeMarket.refundedDispute := by
  obtain ⟨bound,_,status,_⟩ := finalizeExact wire sp ok
  rw [status]
  exact tieIff (by rfl) bound.2.2.2

private theorem paymentValue {amount a b r : UInt64}
    (ok : payment status side a b r s = .ok amount t) :
    amount.toNat = entitlement status side a b r ∧ t = s := by
  simp only [payment,bind_ok_iff,checkedAdd64_ok_iff] at ok
  obtain ⟨pot,_,⟨_,_,sum,rfl⟩,_,_,add,rfl⟩ := ok
  rw [add, AuraIndependentMarket.creditExact sum]
  simp only [entitlement,UInt64.toNat_zero,Nat.add_zero,true_and]

private theorem transfer {amount marker : UInt64}
    (either : marker = 936 ∨ marker = 944)
    (ok : payOnce record wallet marker amount s = .ok () post) :
    s.readU64 (field marker) = 0 ∧ post.readU64 (field marker) = 1 ∧
    (post.readU64 (balance wallet)).toNat = (s.readU64 (balance wallet)).toNat + amount.toNat ∧
    (post.readU64 (balance record)).toNat + amount.toNat = (s.readU64 (balance record)).toNat := by
  simp only [payOnce,SettlementReserve.pay,AccountView.readDataU64,AccountView.writeDataU64,
    AccountView.lamports,AccountView.setLamports,bind_ok_iff,rawLoadU64_ok_iff,rawStoreU64_ok_iff,
    require_ok_iff,beq_iff_eq,checkedSub64_ok_iff,checkedAdd64_ok_iff] at ok
  obtain ⟨_,_,⟨rfl,rfl⟩,_,_,⟨fresh,rfl⟩,_,_,pay,write⟩ := ok
  obtain ⟨_,_,⟨rfl,rfl⟩,_,_,⟨rfl,rfl⟩,_,_,⟨funded,_,debit,rfl⟩,
    _,_,⟨_,_,credit,rfl⟩,_,_,rfl,rfl⟩ := pay
  subst post
  refine ⟨fresh,readU64_writeU64_same' ..,?_⟩
  rcases either with rfl|rfl <;> constructor
  all_goals
    repeat first
      | rw [readU64_writeU64_same']
      | rw [readU64_writeU64_disjoint_span _ _ _ _ (by decide) (by decide)
          (by unfold spansDisjoint; decide)]
  all_goals first | exact credit | exact (congrArg (· + amount.toNat) debit).trans (Nat.sub_add_cancel funded)

/-- Successful releases pay the correct owner, consume one marker and
    debit exactly the amount credited. The input status is rechecked. -/
theorem releaseExact (wire : Wire.Release s side) (ok : entrypoint input s = .ok () post) :
    Bound s record event releaseProgram ∧ s.readU64 (field 0) = ruling s event ∧ side < 2 ∧
    readPubkey s (AccountView.keyPtr wallet) =
      readPubkey s (AccountView.dataPtr record + recipientOffset side) ∧
    s.readU64 (field (releasedOffset side)) = 0 ∧ post.readU64 (field (releasedOffset side)) = 1 ∧
    (post.readU64 (balance wallet)).toNat = (s.readU64 (balance wallet)).toNat + gross s side ∧
    (post.readU64 (balance record)).toNat + gross s side = (s.readU64 (balance record)).toNat := by
  rw [wire.entry] at ok
  obtain ⟨_,initial,owned,t0⟩ := (bind_ok_iff ..).mp ok
  have eq := ownedKept owned
  subst initial
  obtain ⟨_,v,version,t1⟩ := (bind_ok_iff ..).mp t0
  simp only [requireVersion,AccountView.readDataU64,bind_ok_iff,rawLoadU64_ok_iff,require_ok_iff] at version
  have same : v = s := by grind
  subst v
  obtain ⟨_,q,valid,t2⟩ := (bind_ok_iff ..).mp t1
  have ⟨bound,eq⟩ := (require_ok_iff ..).mp valid
  subst q
  have small := of_decide_eq_true bound
  obtain ⟨status,q,read,t3⟩ := (bind_ok_iff ..).mp t2
  have ⟨value,eq⟩ := (rawLoadU64_ok_iff ..).mp read
  subst q status
  obtain ⟨_,q,closed,t4⟩ := (bind_ok_iff ..).mp t3
  have eq := ((require_ok_iff ..).mp closed).2
  subst q
  obtain ⟨expected,mid,decisionOk,t5⟩ := (bind_ok_iff ..).mp t4
  have ⟨canonical,score,eq⟩ := decisionIff.mp decisionOk
  subst mid
  obtain ⟨_,q,matchStatus,t6⟩ := (bind_ok_iff ..).mp t5
  have ⟨actual,eq⟩ := (require_ok_iff ..).mp matchStatus
  subst q
  have actual' := beq_iff_eq.mp actual
  have correct := actual'.trans score
  obtain ⟨_,q,nd,t7⟩ := (bind_ok_iff ..).mp t6
  have eq := ((requireNonDup_ok_iff ..).mp nd).2
  subst q
  obtain ⟨_,q,wr,t8⟩ := (bind_ok_iff ..).mp t7
  have eq := ((requireWritable_ok_iff ..).mp wr).2
  subst q
  obtain ⟨_,q,key,t9⟩ := (bind_ok_iff ..).mp t8
  have ⟨recipient,eq⟩ := (requireKeyEq_ok_iff ..).mp key
  subst q
  simp only [bind_ok_iff,AccountView.readDataU64,rawLoadU64_ok_iff] at t9
  obtain ⟨_,_,⟨rfl,rfl⟩,_,_,⟨rfl,rfl⟩,_,_,⟨rfl,rfl⟩,amount,q,price,paid⟩ := t9
  have ⟨computed,eq⟩ := paymentValue price
  subst q
  have offsets : releasedOffset side = 936 ∨ releasedOffset side = 944 := by
    unfold releasedOffset
    split <;> decide
  have result := transfer offsets paid
  rw [computed] at result
  exact ⟨canonical,correct,small,recipient,result⟩

end Foundra.AuraObserveMarket.Settlement
