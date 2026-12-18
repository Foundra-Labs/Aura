import Foundra.AuraIndependentBudget
import Foundra.AuraIndependentPayment
import Foundra.AuraIndependentFinalize

set_option warningAsError true
open LeanSVM LeanSVM.Verify
namespace Foundra.AuraIndependentMarket.Payment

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

variable {s post : SvmState} {program : Ptr} {side amount : UInt64} {rent : Nat}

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
    ∃ post value, release record wallet program side s = .ok () post ∧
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

theorem emptyDelivery (ready : Eligible s program side) (bounded : fits s)
    (funded : solvent s rent) (empty : s.readU64 (balance wallet) = 0) :
    ∃ post value, release record wallet program side s = .ok () post ∧
      Paid s post (releasedOffset side) (releasedOffset (1-side)) value ∧
      (post.readU64 (balance wallet)).toNat = gross s side ∧
      solvent post rent ∧ fits post ∧ due post side = 0 ∧ due post (1-side) = due s (1-side) := by
  have room : (s.readU64 (balance wallet)).toNat + gross s side < 2^64 := by
    obtain ⟨v,_,eq⟩ := paymentExact s (s.readU64 (field 0)) side _ _ _ bounded
    rw [empty,UInt64.toNat_zero,Nat.zero_add,gross,← eq]
    exact UInt64.toNat_lt _
  obtain ⟨p,v,ok,paid,price,rest⟩ := deliver ready bounded funded room
  exact ⟨p,v,ok,paid,by rw [paid.credit,empty,UInt64.toNat_zero,Nat.zero_add,price],rest⟩


abbrev lengthAddr := wallet + 10336
abbrev commandAddr := lengthAddr + 8
abbrev programAddr := commandAddr + 16

/-- A release needs the escrow and one zero-data recipient. No third
    account, recipient signature, authority, or special payer is checked. -/
structure Wire (s : SvmState) (side : UInt64) : Prop where
  count : s.readU64 Seal.input = 2
  first : s.readU8 record = ABI.nonDupMarker
  size : s.readU64 (record + ABI.accDataLenOffset) = recordSize
  recipient : s.readU8 wallet = ABI.nonDupMarker
  zero : s.readU64 (wallet + ABI.accDataLenOffset) = 0
  len : s.readU64 lengthAddr = 16
  op : s.readU64 commandAddr = 6
  selection : s.readU64 (commandAddr + 8) = side

theorem Wire.entry {s : SvmState} {side : UInt64} (w : Wire s side) :
    entrypoint Seal.input s = release record wallet programAddr side s := by
  have accounts : Input.numAccounts Seal.input s = .ok 2 s := by
    simp only [Input.numAccounts, rawLoadU64, w.count]
  have first : AccountView.nextCursor (Input.firstAccount Seal.input) s = .ok wallet s := by
    apply (nextCursor_ok_iff ..).mpr
    refine ⟨rfl, ?_⟩
    rw [show Input.firstAccount Seal.input = record by rfl,w.first,w.size]
    decide
  have second : AccountView.nextCursor wallet s = .ok lengthAddr s := by
    apply (nextCursor_ok_iff ..).mpr
    refine ⟨rfl, ?_⟩
    rw [w.recipient,w.zero]
    decide
  have skip : Input.skipAccounts lengthAddr (2 - 2) s = .ok lengthAddr s := by
    rw [Input.skipAccounts, dite_eq_left (by decide)]
    rfl
  have enough : SolanaM.require (decide ((2 : UInt64) >= 2)) Err.notEnoughAccountKeys s =
      .ok () s := by rfl
  have parse : Input.parse2 Seal.input s =
      .ok (record, wallet, ⟨commandAddr, 16⟩, programAddr) s := by
    simp only [Input.parse2, bind, SolanaM.bind, accounts, enough, first, second, skip, rawLoadU64, w.len]
    <;> rfl
  have op : loadU64 commandAddr 0 s = .ok 6 s := by
    simp only [loadU64, rawLoadU64, UInt64.add_zero, w.op]
  have select : loadU64 commandAddr 8 s = .ok side s := by
    simp only [loadU64, rawLoadU64, w.selection]
  simp only [entrypoint, bind, SolanaM.bind, accounts, parse, SolanaM.require,
    show ((2 : UInt64) == 4) = false by decide, show ((16 : UInt64) == 88) = false by decide,
    Bool.false_eq_true, beq_self_eq_true, ↓reduceIte, SolanaM.pure, op, select]
  <;> rfl

end Foundra.AuraIndependentMarket.Payment
