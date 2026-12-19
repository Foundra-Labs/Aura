import Foundra.AuraObserveMarket
import Foundra.AuraIndependentBudget
import LeanSVM.Verify.Specs

/-! Constructive delivery on an aligned V8 market, one original beneficiary
    and the canonical event. No other wallet or signer is required. The
    decision premise concerns only the independent, read-only event check. -/
set_option warningAsError true
open LeanSVM LeanSVM.Verify
namespace Foundra.AuraObserveMarket.Delivery
open AuraIndependentMarket (payOnce payment paymentExact entitlement conserved reserveFloor
  releasedOffset recipientOffset yesReleasedOffset noReleasedOffset reserveOffset)

abbrev input : Ptr := 0x400000000
abbrev record : AccountView := input + 8
abbrev wallet : AccountView := record + ((recordSize + ABI.accStrideRoundAdd) &&& ABI.align8Mask)
abbrev event : AccountView := wallet + ABI.accFixedStride
abbrev balance (a : AccountView) := a + ABI.accLamportsOffset
abbrev field (off : UInt64) := record + (ABI.accDataOffset + off)

def Markers (mine other : UInt64) : Prop :=
  (mine = yesReleasedOffset ∧ other = noReleasedOffset) ∨
  (mine = noReleasedOffset ∧ other = yesReleasedOffset)

/-- The payment changes two balances and consumes exactly one entitlement.
    The status, slot, stakes, reserve and other entitlement are unchanged. -/
structure Paid (s post : SvmState) (mine other amount : UInt64) : Prop where
  credit : (post.readU64 (balance wallet)).toNat = (s.readU64 (balance wallet)).toNat + amount.toNat
  debit : (post.readU64 (balance record)).toNat + amount.toNat = (s.readU64 (balance record)).toNat
  marked : post.readU64 (field mine) = 1
  untouched : post.readU64 (field other) = s.readU64 (field other)
  status : post.readU64 (field 0) = s.readU64 (field 0)
  slot : post.readU64 (field DirectRange.finalSlotOffset) = s.readU64 (field DirectRange.finalSlotOffset)
  reserve : post.readU64 (field reserveOffset) = s.readU64 (field reserveOffset)
  yesStake : post.readU64 (field DirectRange.yesStakeOffset) = s.readU64 (field DirectRange.yesStakeOffset)
  frame : ∀ x, ¬inSpan (field mine) 8 x → ¬inSpan (balance wallet) 8 x →
    ¬inSpan (balance record) 8 x → post.mem x = s.mem x
  noStake : post.readU64 (field DirectRange.noStakeOffset) = s.readU64 (field DirectRange.noStakeOffset)

variable {s post : SvmState} {mine other amount : UInt64}

/-- No condition on the counterparty account or signature is needed. -/
theorem payExact (markers : Markers mine other) (fresh : s.readU64 (field mine) = 0)
    (funded : amount.toNat ≤ (s.readU64 (balance record)).toNat)
    (room : (s.readU64 (balance wallet)).toNat + amount.toNat < 2^64) :
    ∃ post, payOnce record wallet mine amount s = .ok () post ∧ Paid s post mine other amount := by
  have transfer : SettlementReserve.pay record wallet amount s = .ok ()
      ((s.writeU64 (balance record) (s.readU64 (balance record) - amount)).writeU64
        (balance wallet) (s.readU64 (balance wallet) + amount)) := by
    simp only [SettlementReserve.pay, AccountView.lamports, AccountView.setLamports,
      bind, SolanaM.bind, rawLoadU64, rawStoreU64,
      checkedSub64_succeeds _ _ _ _ funded, checkedAdd64_succeeds _ _ _ room]
  unfold field at fresh
  simp only [payOnce, AccountView.readDataU64, rawLoadU64, bind, SolanaM.bind, fresh,
    SolanaM.require, beq_self_eq_true, ↓reduceIte, SolanaM.pure, transfer,
    AccountView.writeDataU64, rawStoreU64]
  refine ⟨_, rfl, ?_⟩
  rcases markers with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> constructor
  all_goals
    repeat first
      | rw [readU64_writeU64_same']
      | rw [readU64_writeU64_disjoint_span _ _ _ _ (by decide) (by decide)
          (by unfold spansDisjoint; decide)]
  all_goals first
    | exact u64_add_toNat_noWrap room
    | rw [u64_sub_toNat_noWrap funded]; omega
    | intro x hm hw hr
      rw [mem_writeU64_outside_span _ _ x _ (by decide) hm,
        mem_writeU64_outside_span _ _ x _ (by decide) hw,
        mem_writeU64_outside_span _ _ x _ (by decide) hr]

/-- Even a different payee or amount cannot reuse a consumed side. -/
theorem Paid.noSecondPayment (paid : Paid s post mine other amount) (recipient : AccountView)
    (newAmount : UInt64) :
    payOnce record recipient mine newAmount post = .err Err.invalidAccountData post := by
  have used := paid.marked
  unfold field at used
  simp [payOnce, AccountView.readDataU64, rawLoadU64, bind, SolanaM.bind, used,
    SolanaM.require, SolanaM.fail]

/-- The event, instruction data and program address are all outside the
    write set. This statement does not depend on the event contents. -/
theorem Paid.eventUnchanged (paid : Paid s post mine other amount)
    (markers : Markers mine other) (x : Ptr) (high : event ≤ x) :
    post.mem x = s.mem x := by
  apply paid.frame x
  all_goals
    rcases markers with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
      intro bad <;>
      exact (Nat.not_lt_of_le (Nat.le_trans (by decide) (UInt64.le_iff_toNat_le.mp high))) bad.2

variable {program : Ptr} {side : UInt64}

/-- The read-only guards of the three-account release. The beneficiary need
    only be writable. No signature, positive balance or second payee appears. -/
structure Eligible (s : SvmState) (program : Ptr) (side : UInt64) : Prop where
  owned : PublicMarket.writableOwned record program recordSize s = .ok () s
  version : s.readU64 (field AuraProofMarket.versionOffset) = schemaVersion
  valid : side < 2
  decided : s.readU64 (field 0) ≠ DirectRange.live
  checked : decision record event program s = .ok (s.readU64 (field 0)) s
  zeroData : s.readU64 (wallet + ABI.accDataLenOffset) = 0
  distinct : s.mem wallet = ABI.nonDupMarker
  writable : s.readU8 (wallet + ABI.accIsWritableOffset) ≠ 0
  recipient : readPubkey s (AccountView.keyPtr wallet) =
    readPubkey s (AccountView.dataPtr record + recipientOffset side)
  fresh : s.readU64 (field (releasedOffset side)) = 0

theorem releaseFunded (ready : Eligible s program side)
    (priced : payment (s.readU64 (field 0)) side (s.readU64 (field DirectRange.yesStakeOffset))
      (s.readU64 (field DirectRange.noStakeOffset)) (s.readU64 (field reserveOffset)) s = .ok amount s)
    (funded : amount.toNat ≤ (s.readU64 (balance record)).toNat)
    (room : (s.readU64 (balance wallet)).toNat + amount.toNat < 2^64) :
    ∃ post, release record wallet event program side s = .ok () post ∧
      Paid s post (releasedOffset side) (releasedOffset (1-side)) amount := by
  have markers : Markers (releasedOffset side) (releasedOffset (1-side)) := by
    have valid : side.toNat < 2 := UInt64.lt_iff_toNat_lt.mp ready.valid
    have h : side = 0 ∨ side = 1 := by
      simp only [← UInt64.toNat_inj, UInt64.toNat_zero, UInt64.toNat_one]; omega
    rcases h with rfl|rfl
    · exact .inl ⟨rfl,rfl⟩
    · exact .inr ⟨rfl,rfl⟩
  obtain ⟨post, transfer, paid⟩ := payExact markers ready.fresh funded room
  refine ⟨post, ?_, paid⟩
  have nondup : AccountView.requireNonDup wallet Err.invalidAccountData s = .ok () s :=
    (requireNonDup_ok_iff ..).mpr ⟨ready.distinct,rfl⟩
  have write : AccountView.requireWritable wallet Err.invalidAccountData s = .ok () s :=
    (requireWritable_ok_iff ..).mpr ⟨ready.writable,rfl⟩
  have addr := (requireKeyEq_ok_iff _ _ Err.invalidArgument s s).mpr ⟨ready.recipient,rfl⟩
  have version := ready.version
  have done := bne_iff_ne.mpr ready.decided
  have checked := ready.checked
  unfold field at version done checked priced
  simp only [release, bind, SolanaM.bind, ready.owned, requireVersion,
    AccountView.readDataU64, rawLoadU64, version, SolanaM.require, beq_self_eq_true,
    SolanaM.pure, decide_eq_true_eq, ready.valid, done, checked, ↓reduceIte, nondup, write, addr, priced, transfer]

def gross (s : SvmState) (side : UInt64) : Nat :=
  entitlement (s.readU64 (field 0)) side (s.readU64 (field DirectRange.yesStakeOffset))
    (s.readU64 (field DirectRange.noStakeOffset)) (s.readU64 (field reserveOffset))

def due (s : SvmState) (side : UInt64) : Nat :=
  if s.readU64 (field (releasedOffset side)) = 0 then gross s side else 0

def solvent (s : SvmState) (rent : Nat) : Prop :=
  rent + due s 0 + due s 1 ≤ (s.readU64 (balance record)).toNat

def fits (s : SvmState) : Prop :=
  (s.readU64 (field DirectRange.yesStakeOffset)).toNat +
  (s.readU64 (field DirectRange.noStakeOffset)).toNat +
    2 * (s.readU64 (field reserveOffset)).toNat < 2^64

theorem fundedAtSeal {s : SvmState} {rent : Nat}
    (funded : rent + (s.readU64 (field DirectRange.yesStakeOffset)).toNat +
      (s.readU64 (field DirectRange.noStakeOffset)).toNat +
      2 * (s.readU64 (field reserveOffset)).toNat ≤ (s.readU64 (balance record)).toNat) :
    solvent s rent ∧ fits s := by
  have all := conserved (s.readU64 (field 0)) (s.readU64 (field DirectRange.yesStakeOffset))
    (s.readU64 (field DirectRange.noStakeOffset)) (s.readU64 (field reserveOffset))
  have bound := UInt64.toNat_lt (s.readU64 (balance record))
  simp only [solvent,due,gross,fits]
  repeat' split
  all_goals omega

variable {rent : Nat}

private theorem casesSide (lt : side < 2) : side = 0 ∨ side = 1 := by
  have lim : side.toNat < 2 := UInt64.lt_iff_toNat_lt.mp lt
  simp only [← UInt64.toNat_inj, UInt64.toNat_zero, UInt64.toNat_one]
  omega

/-- Whichever claim happens first, the opposite claim remains fully funded.
    The amount retained in excess of all pending payments is invariant. -/
theorem Paid.independent (paid : Paid s post (releasedOffset side) (releasedOffset (1-side)) amount)
    (sideOk : side < 2) (fresh : s.readU64 (field (releasedOffset side)) = 0)
    (price : amount.toNat = gross s side) :
    due post side = 0 ∧ due post (1-side) = due s (1-side) ∧
    (post.readU64 (balance record)).toNat + (due s 0 + due s 1) =
      (s.readU64 (balance record)).toNat + (due post 0 + due post 1) ∧
    fits post = fits s := by
  have mine : due post side = 0 := by simp [due,paid.marked]
  have before : due s side = amount.toNat := by rw [due,ite_eq_left fresh,price]
  have other : due post (1-side) = due s (1-side) := by
    simp only [due,paid.untouched,gross,paid.status,paid.yesStake,paid.noStake,paid.reserve]
  refine ⟨mine,other,?_,by simp only [fits,paid.yesStake,paid.noStake,paid.reserve]⟩
  have bal := paid.debit
  rcases casesSide sideOk with rfl | rfl
  · rw [show (1:UInt64)-0 = 1 by decide] at other
    omega
  · rw [show (1:UInt64)-1 = 0 by decide] at other
    omega

/-- Complete source path for the selected recipient. There is no hypothesis
    about the other wallet's balance, existence, signature or willingness. -/
theorem deliver (ready : Eligible s program side) (bounded : fits s)
    (funded : solvent s rent)
    (room : (s.readU64 (balance wallet)).toNat + gross s side < 2^64) :
    ∃ post value, release record wallet event program side s = .ok () post ∧
      Paid s post (releasedOffset side) (releasedOffset (1-side)) value ∧
      value.toNat = gross s side ∧ solvent post rent ∧ fits post ∧
      due post side = 0 ∧ due post (1-side) = due s (1-side) := by
  obtain ⟨value,charged,price⟩ := paymentExact s (s.readU64 (field 0)) side _ _ _ bounded
  change value.toNat = gross s side at price
  have enough : value.toNat ≤ (s.readU64 (balance record)).toNat := by
    have eq : due s side = value.toNat := by rw [due,ite_eq_left ready.fresh,price]
    unfold solvent at funded
    rcases casesSide ready.valid with rfl | rfl <;> omega
  obtain ⟨post,ok,paid⟩ := releaseFunded ready charged enough (by rwa [price])
  obtain ⟨mine,other,total,stable⟩ := paid.independent ready.valid ready.fresh price
  exact ⟨post,value,ok,paid,price,by unfold solvent at *; omega,stable.symm ▸ bounded,mine,other⟩

/-- Empty-wallet delivery needs neither a balance nor a headroom assumption.
    The recipient gets its full entitlement, the market keeps its rent and
    every remaining liability, and the event bytes remain unchanged. -/
theorem emptyDelivery (ready : Eligible s program side) (bounded : fits s)
    (funded : solvent s rent) (empty : s.readU64 (balance wallet) = 0)
    {minimum : Nat} (covered : minimum ≤ (s.readU64 (field reserveOffset)).toNat) :
    ∃ post value, release record wallet event program side s = .ok () post ∧
      Paid s post (releasedOffset side) (releasedOffset (1-side)) value ∧
      (post.readU64 (balance wallet)).toNat = gross s side ∧
      minimum ≤ (post.readU64 (balance wallet)).toNat ∧
      rent ≤ (post.readU64 (balance record)).toNat ∧
      solvent post rent ∧ fits post ∧ due post side = 0 ∧ due post (1-side) = due s (1-side) ∧
      ∀ x : Ptr, event ≤ x → post.mem x = s.mem x := by
  have room : (s.readU64 (balance wallet)).toNat + gross s side < 2^64 := by
    obtain ⟨v,_,eq⟩ := paymentExact s (s.readU64 (field 0)) side _ _ _ bounded
    rw [empty,UInt64.toNat_zero,Nat.zero_add,gross,← eq]
    exact UInt64.toNat_lt _
  obtain ⟨p,v,ok,paid,price,kept,width,mine,theirs⟩ := deliver ready bounded funded room
  have exactCredit : (p.readU64 (balance wallet)).toNat = gross s side := by
    rw [paid.credit,empty,UInt64.toNat_zero,Nat.zero_add,price]
  refine ⟨p,v,ok,paid,exactCredit,?_,?_,kept,width,mine,theirs,paid.eventUnchanged ?_⟩
  · rw [exactCredit]
    exact Nat.le_trans covered (reserveFloor _ _ _ _ _)
  · unfold solvent at kept
    omega
  · rcases casesSide ready.valid with rfl | rfl
    · exact .inl ⟨rfl,rfl⟩
    · exact .inr ⟨rfl,rfl⟩

/-- At first release a single funding inequality implies the checked
    additions, available funds and record rent premises. -/
theorem emptyAtSeal (ready : Eligible s program side)
    (funded : rent + (s.readU64 (field DirectRange.yesStakeOffset)).toNat +
      (s.readU64 (field DirectRange.noStakeOffset)).toNat +
      2 * (s.readU64 (field reserveOffset)).toNat ≤ (s.readU64 (balance record)).toNat)
    (empty : s.readU64 (balance wallet) = 0)
    {minimum : Nat} (covered : minimum ≤ (s.readU64 (field reserveOffset)).toNat) :
    ∃ post, release record wallet event program side s = .ok () post ∧
      (post.readU64 (balance wallet)).toNat = gross s side ∧
      (post.readU64 (balance record)).toNat + gross s side = (s.readU64 (balance record)).toNat ∧
      minimum ≤ (post.readU64 (balance wallet)).toNat ∧
      post.readU64 (field (releasedOffset side)) = 1 ∧
      solvent post rent ∧ due post side = 0 ∧ due post (1-side) = due s (1-side) := by
  obtain ⟨backed,width⟩ := fundedAtSeal funded
  obtain ⟨p,v,ok,paid,price,floor,_,kept,_,used,theirs,_⟩ :=
    emptyDelivery ready width backed empty covered
  refine ⟨p,ok,price,?_,floor,paid.marked,kept,used,theirs⟩
  rw [←price,paid.credit,empty,UInt64.toNat_zero,Nat.zero_add,paid.debit]

end Foundra.AuraObserveMarket.Delivery
