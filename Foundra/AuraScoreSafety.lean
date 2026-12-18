import Foundra.AuraScoreFrame
import Foundra.AuraIndependentBudget

/-! Safety of the actual finalization and release handlers for an ordinary
    serialized input. The world supplies scores x and y. At least one row
    must match those scores or be absent or revoked. No assumption about
    the proposal, challenge, reviewer honesty or outcome is required. -/
set_option warningAsError true
open LeanSVM LeanSVM.Verify
namespace Foundra.AuraScoreMarket.Safety
open AuraScoreRule (OneHonest Correct decideScore noWrongAward)
open AuraChallengeMarket (refundedDispute)
open AuraIndependentMarket (payment entitlement payOnce reserveOffset releasedOffset recipientOffset)

abbrev input : Ptr := 0x400000000
abbrev record : AccountView := input + 8
abbrev wallet : AccountView := record + ((recordSize + ABI.accStrideRoundAdd) &&& ABI.align8Mask)
abbrev data := AccountView.dataPtr record
abbrev field (offset : UInt64) := record + (ABI.accDataOffset + offset)
abbrev balance (a : Ptr) := a + ABI.accLamportsOffset
abbrev row := data + scoresOffset
abbrev Kept (s t : SvmState) := ∀ p : Ptr, input ≤ p → t.mem p = s.mem p

def HonestRow (s : SvmState) (x y : UInt64) : Prop :=
  OneHonest (s.readU64 (row+0)) (s.readU64 (row+8)) (s.readU64 (row+16))
    (s.readU64 (row+24)) (s.readU64 (row+32)) (s.readU64 (row+40))
    (s.readU64 (row+48)) (s.readU64 (row+56)) (s.readU64 (row+64)) x y

def Safe (status x y : UInt64) := status = refundedDispute ∨ Correct status x y

variable {s t u post : SvmState} {x y status side program : UInt64}

private theorem word (kept : Kept s t) (p : Ptr) (lo : input ≤ p) (hi : p.toNat + 8 ≤ 2^64) :
    t.readU64 p = s.readU64 p := by
  apply readU64_eq_of_memEqRange hi
  intro x hx
  exact kept x (UInt64.le_trans lo (UInt64.le_iff_toNat_le.mpr hx.1))

theorem honestPreserved (kept : Kept s t) (h : HonestRow s x y) : HonestRow t x y := by
  simp (disch := decide) only [HonestRow, word kept]
  exact h

theorem scoresSafe {proposal : UInt64} (h : HonestRow s x y)
    (ok : scoreStatus data proposal s = .ok status t) : Safe status x y ∧ t = s := by
  simp only [scoreStatus,loadU64,rawLoadU64,bind,SolanaM.bind,pure,SolanaM.pure,
    SvmStep.ok.injEq] at ok
  obtain ⟨rfl,rfl⟩ := ok
  refine ⟨?_,rfl⟩
  unfold Safe
  apply Decidable.or_iff_not_imp_left.mpr
  intro paid
  obtain ⟨choice,correct⟩ := noWrongAward h paid
  rw [choice]
  exact correct

theorem decisionSafe (lo : 0x200000100 ≤ s.stackSp) (hi : s.stackSp ≤ 0x200001000)
    (h : HonestRow s x y) (ok : decision data s = .ok status t) :
    Safe status x y ∧ Kept s t := by
  obtain ⟨value,mid,chosen,scored⟩ := (bind_ok_iff ..).mp ok
  have kept := candidateFrame lo hi chosen
  obtain ⟨result,rfl⟩ := scoresSafe (honestPreserved kept h) scored
  exact ⟨result,kept⟩

private theorem ownedKept
    (owned : PublicMarket.writableOwned record program recordSize s = .ok () u) : u = s := by
  obtain ⟨_,v,checked,hw⟩ := (bind_ok_iff ..).mp owned
  obtain ⟨_,w,nondup,checked⟩ := (bind_ok_iff ..).mp checked
  obtain ⟨_,z,key,checked⟩ := (bind_ok_iff ..).mp checked
  obtain ⟨_,q,len,size⟩ := (bind_ok_iff ..).mp checked
  exact ((requireWritable_ok_iff ..).mp hw).2.trans (((require_ok_iff ..).mp size).2.trans
    (((rawLoadU64_ok_iff ..).mp len).2.trans (((requireKeyEq_ok_iff ..).mp key).2.trans
      ((requireNonDup_ok_iff ..).mp nondup).2)))

theorem finalizeSafe (sp : s.stackSp = 0x200001000)
    (h : HonestRow s x y) (ok : finalize record program s = .ok () post) :
    s.readU64 (field AuraChallengeMarket.resolveByOffset) ≤ s.slot ∧
    Safe (post.readU64 (field 0)) x y ∧ post.readU64 (field DirectRange.finalSlotOffset) = s.slot := by
  obtain ⟨_,initial,owned,tail⟩ := (bind_ok_iff ..).mp ok
  have eq := ownedKept owned
  subst initial
  obtain ⟨_,v,live,tail⟩ := (bind_ok_iff ..).mp tail
  simp only [requireLive,requireVersion,PublicMarket.requireStatus,AccountView.readDataU64,
    bind_ok_iff,rawLoadU64_ok_iff,require_ok_iff] at live
  have same : v = s := by grind
  subst v
  obtain ⟨mid,clock,stack,mem⟩ := getClockSlot_succeeds s (by rw [sp]; decide) (by rw [sp]; decide)
  have kept : Kept s mid := by
    intro p lower
    apply mem p
    rw [sp]
    have l : 17179869184 ≤ p.toNat := UInt64.le_iff_toNat_le.mp lower
    intro bad
    have r : p.toNat < 8589938688 := bad.2
    omega
  obtain ⟨now,z,read,t1⟩ := (bind_ok_iff ..).mp tail
  rw [clock] at read
  cases read
  obtain ⟨deadline,_,read,t2⟩ := (bind_ok_iff ..).mp t1
  obtain ⟨rfl,rfl⟩ := (rawLoadU64_ok_iff ..).mp read
  obtain ⟨_,_,gate,t3⟩ := (bind_ok_iff ..).mp t2
  obtain ⟨late,rfl⟩ := (require_ok_iff ..).mp gate
  obtain ⟨result,target,resolved,t4⟩ := (bind_ok_iff ..).mp t3
  have right := (decisionSafe (by rw [stack,sp]; decide) (by rw [stack,sp]; decide)
    (honestPreserved kept h) resolved).1
  simp only [AccountView.writeDataU64,bind,SolanaM.bind,rawStoreU64,SvmStep.ok.injEq] at t4
  obtain ⟨_,rfl⟩ := t4
  refine ⟨?_,?_,?_⟩
  · simp only [decide_eq_true_eq] at late
    rw [← word kept _ (by decide) (by decide)]
    exact late
  · rw [readU64_writeU64_same']
    exact right
  · rw [readU64_writeU64_disjoint_span _ _ _ _ (by decide) (by decide)
      (by unfold spansDisjoint; decide),readU64_writeU64_same']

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

def due (s : SvmState) (side : UInt64) :=
  entitlement (s.readU64 (field 0)) side (s.readU64 (field DirectRange.yesStakeOffset))
    (s.readU64 (field DirectRange.noStakeOffset)) (s.readU64 (field reserveOffset))

/-- Even an arbitrary stored status must pass the score rule again. A successful
    release credits the correct recipient with precisely the entitlement and
    consumes its marker. No earlier successful finalize is a premise. -/
theorem releaseSafe (sp : s.stackSp = 0x200001000)
    (h : HonestRow s x y) (ok : release record wallet program side s = .ok () post) :
    Safe (s.readU64 (field 0)) x y ∧ side < 2 ∧
    readPubkey s (AccountView.keyPtr wallet) = readPubkey s (data + recipientOffset side) ∧
    s.readU64 (field (releasedOffset side)) = 0 ∧ post.readU64 (field (releasedOffset side)) = 1 ∧
    (post.readU64 (balance wallet)).toNat = (s.readU64 (balance wallet)).toNat + due s side ∧
    (post.readU64 (balance record)).toNat + due s side = (s.readU64 (balance record)).toNat := by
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
  obtain ⟨right,kept⟩ := decisionSafe (by rw [sp]; decide) (by rw [sp]; decide) h decisionOk
  obtain ⟨_,q,matchStatus,t6⟩ := (bind_ok_iff ..).mp t5
  have ⟨actual,eq⟩ := (require_ok_iff ..).mp matchStatus
  subst q
  have actual' := beq_iff_eq.mp actual
  subst expected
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
  refine ⟨right,small,?_,?_⟩
  · unfold recipientOffset at *
    split <;> rename_i cond <;>
      simp (disch := decide) only [cond,↓reduceIte,readPubkey,word kept] at recipient <;>
      exact recipient
  · unfold due field
    rcases offsets with a|a <;> rw [a] at result ⊢ <;>
      simp (disch := decide) only [word kept] at result <;> exact result

end Foundra.AuraScoreMarket.Safety
