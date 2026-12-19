import Foundra.AuraEarnedCoalition
import Foundra.AuraEarnedVerdict

set_option warningAsError true
open LeanSVM LeanSVM.Verify
namespace Foundra.AuraEarned

/-- The complete advisory accounting guarantee for one initialized record.
    The signer predicate is arbitrary, even one chosen after the history.
    Distinct jobs are counted directly from the instructions, without
    deduplication or a trusted off-chain tally. -/
theorem earnedInfluence {input data ix account board program : Ptr} {u v : SvmState}
    {cs : List Call} {t : Ledger}
    (parse : Input.parse2 input u = .ok (account,board,(⟨ix,64⟩ : LeanSVM.ByteSlice),program) u)
    (layout : data = AccountView.dataPtr account)
    (bound : data.toNat + 5000 ≤ 2^64)
    (init : u.readU64 data = 0) (ok : entrypoint input u = .ok () v)
    (h : History (ledger data v) cs t) (owns : Pubkey → Bool) :
    (claims cs).Nodup ∧ (votes cs).Nodup ∧ (claims cs).length ≤ 8 ∧
    t.issued = (claims cs).length * 2^55 ∧ t.issued ≤ 2^58 ∧
    ballotsBy owns cs ⊆ ownedJobs owns cs ∧
    (ballotsBy owns cs).length * 2^55 ≤ earnedBy owns cs ∧ earnedBy owns cs ≤ t.issued ∧
    (t.result = 1 ↔ 5 ≤ (ballotsFor 1 cs).length) ∧
    (t.result = 2 ↔ 5 ≤ (ballotsFor 2 cs).length) ∧
    (t.result = 0 ↔ (ballotsFor 1 cs).length ≤ 4 ∧ (ballotsFor 2 cs).length ≤ 4) := by
  obtain ⟨_,zero,yes,no,result,empty⟩ := initEffect parse layout bound init ok
  have fresh : ∀ j, (ledger data v).phase j = 0 := by
    intro j
    by_cases hj : j < 8
    · simp [ledger, hj, empty j hj]
    · simp [ledger, hj]
  obtain ⟨cn,vn,_,amt,lim,_,num⟩ := fromInitialization parse layout bound init ok h
  obtain ⟨paid,spent,earned,_⟩ := spendingBound h fresh (by simp [ledger, zero]) owns
  exact ⟨cn,vn,num,amt,lim,paid,spent,earned,verdictHistory h yes no result⟩

end Foundra.AuraEarned
