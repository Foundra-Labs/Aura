import Outcomes
import Svm.Proof.Commit

/-! The bank-level obligation for settlement. We do not identify a source
    return with a VM outcome by definition. On a successful transaction the
    connection between those two representations is an explicit premise.
    On any failed transaction no such premise is needed. -/
set_option warningAsError true
namespace Foundra.AuraIndependentMarket.Ledger
open Svm
open Payment
variable {before after : SlotBank} {tx : Txn} {o : TxnOutcome}
variable {market recipient other : Pubkey}

/-- A key not used for fees or durable nonce advancement. -/
def Ordinary (o : TxnOutcome) (key : Pubkey) : Prop :=
  o.keys[0]? ≠ some key ∧ ∀ n, o.nonce = some n → o.keys[n.index]? ≠ some key

/-- A failed instruction anywhere in a committed transaction, including
    after a tentative successful release, preserves ALL account fields of
    the market and both participants. The fee payer and nonce are excluded. -/
theorem failedSettlement (committed : before.commit tx o = .ok after)
    (failed : o.error.isNone = false) (m : Ordinary o market)
    (r : Ordinary o recipient) (k : Ordinary o other) :
    after.account market = before.account market ∧
    after.account recipient = before.account recipient ∧
    after.account other = before.account other := by
  rw [SlotBank.commit_ok_accounts committed]
  exact ⟨before.commit_failed_untouched tx o _ failed m.1 m.2,
    before.commit_failed_untouched tx o _ failed r.1 r.2,
    before.commit_failed_untouched tx o _ failed k.1 k.2⟩

/-- No dependency on the failed transaction's tentative output vector. -/
theorem discardOutput (b : SlotBank) (t : Txn) (out : TxnOutcome) (junk : Array Account)
    (failed : out.error.isNone = false) :
    b.commit t {out with after := junk} = b.commit t out := by
  have h : b.commitAccounts t.numSignatures {out with after := junk} =
      b.commitAccounts t.numSignatures out := by
    unfold SlotBank.commitAccounts
    cases out.stage <;> simp only [failed, Bool.false_eq_true, ↓reduceIte] <;> rfl
  have cost : txnCost b.features t {out with after := junk} = txnCost b.features t out := rfl
  unfold SlotBank.commit
  simp only [h,cost]

/-- The caller identifies the transaction table index for a given serialized
    account. Its balance is read at the ABI offset, not specified as an award. -/
def OutputAt (o : TxnOutcome) (key : Pubkey) (s : LeanSVM.SvmState)
    (addr : LeanSVM.AccountView) : Prop :=
  ∃ (i : Nat) (a : Account), o.keys[i]? = some key ∧ o.writable[i]? = some true ∧
    o.after[i]? = some a ∧ a.lamports = (s.readU64 (balance addr)).toNat

theorem commitBalance {key : Pubkey} {s : LeanSVM.SvmState} {addr : LeanSVM.AccountView}
    (committed : before.commit tx o = .ok after) (stage : o.stage = .executed)
    (ok : o.error = none) (unique : o.keys.toList.Nodup) (out : OutputAt o key s addr) :
    (after.get key).lamports = (s.readU64 (balance addr)).toNat := by
  obtain ⟨i,a,slot,written,val,eq⟩ := out
  rw [SlotBank.get, SlotBank.commit_ok_accounts committed,
    before.commit_success_at tx o stage ok unique slot, TxnOutcome.storedAt, val, written]
  simp only [Account.stored?]
  split
  · rename_i h
    exact h.symm.trans eq
  · exact eq

/-- For a successfully committed release whose two balance fields match the
    source output, derive the actual ledger credit, debit and preservation
    of the omitted counterparty. This allows a nonempty payee. -/
theorem committedPayment {s t : LeanSVM.SvmState} {i amt : UInt64}
    (paid : Paid s t (releasedOffset i) (releasedOffset (1-i)) amt)
    (price : amt.toNat = gross s i)
    (committed : before.commit tx o = .ok after) (stage : o.stage = .executed)
    (ok : o.error = none) (unique : o.keys.toList.Nodup)
    (oldMarket : (before.get market).lamports = (s.readU64 (balance record)).toNat)
    (oldRecipient : (before.get recipient).lamports = (s.readU64 (balance wallet)).toNat)
    (m : OutputAt o market t record) (r : OutputAt o recipient t wallet)
    (absent : ∀ j : Nat, o.keys[j]? ≠ some other) :
    (after.get recipient).lamports = (before.get recipient).lamports + gross s i ∧
    (after.get market).lamports + gross s i = (before.get market).lamports ∧
    after.account other = before.account other := by
  constructor
  · rw [commitBalance committed stage ok unique r, oldRecipient, paid.credit,price]
  constructor
  · rw [commitBalance committed stage ok unique m, oldMarket, ← price, paid.debit]
  · rw [SlotBank.commit_ok_accounts committed]
    exact before.commit_unwritten tx o other (fun j found => (absent j found).elim)

end Foundra.AuraIndependentMarket.Ledger
