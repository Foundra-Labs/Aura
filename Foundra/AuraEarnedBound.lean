import Foundra.AuraEarnedEffect
import Foundra.AuraEarnedExample
import Foundra.AuraEarnedHistory
import Foundra.AuraEarnedInit
import Foundra.AuraEarnedTally
import Foundra.AuraEarnedWrites

set_option warningAsError true

open LeanSVM LeanSVM.Verify
namespace Foundra.AuraEarned

/-- Discharge the accounting hypotheses directly from the program's accepted
    entrypoint calls. No assumption about honesty or key uniqueness is needed. -/
theorem nativeChange (c : Call) : Change c := by
  obtain ⟨valid,action⟩ := entryEffect c.parse c.layout c.init c.ok
  change c.job < 8 at valid
  have frame : (∀ k, k < 8 → k ≠ c.job →
      c.t.readU64 (jobPtr c.data k) = c.s.readU64 (jobPtr c.data k)) →
      ∀ k, k ≠ c.job → c.after.phase k = c.before.phase k := by
    intro other k ne
    by_cases hk : k < 8
    · simp [Call.after, Call.before, ledger, hk, other k hk ne]
    · simp [Call.after, Call.before, ledger, hk]
  rcases action with ⟨kind,run⟩ | ⟨kind,run⟩
  · obtain ⟨pre,post,inc,lim,other⟩ := claimEffect c.bound valid run
    refine ⟨valid, frame other, .inl ⟨kind, ?_, ?_, inc, lim⟩⟩
    · simp [Call.before, ledger, valid, pre]
    · simp [Call.after, ledger, valid, post]
  · obtain ⟨pre,post,amt,other⟩ := castEffect c.bound valid run
    refine ⟨valid, frame other, .inr ⟨kind, ?_, ?_, congrArg UInt64.toNat amt⟩⟩
    · simp [Call.before, ledger, valid, pre]
    · rcases post with voted | voted <;> simp [Call.after, ledger, valid, voted]

variable {s t : Ledger} {cs : List Call}

/-- The two action logs include every successful call of their kind.
    Neither log may repeat a job. Only a claim increases cumulative issuance. -/
theorem boundedIssuance (h : History s cs t) (b : s.issued ≤ cap.toNat) :
    (claims cs).Nodup ∧ (votes cs).Nodup ∧
    t.issued = s.issued + (claims cs).length * reward.toNat ∧
    t.issued ≤ cap.toNat ∧ (claims cs).length ≤ 8 := by
  obtain ⟨eq,lim⟩ := Accounting.exactAmount nativeChange h b
  refine ⟨Accounting.once nativeChange h 1, Accounting.once nativeChange h 2, eq, lim, ?_⟩
  rw [show reward.toNat = 36028797018963968 from rfl] at eq
  rw [show cap.toNat = 288230376151711744 from rfl] at lim
  omega

/-- From initialization every ballot has a preceding claim. Every job pays
    at most once and can be consumed at most once across the whole history. -/
theorem fromInitialization {input data ix account board program : Ptr} {u v : SvmState}
    (parse : Input.parse2 input u = .ok (account,board,(⟨ix,64⟩ : LeanSVM.ByteSlice),program) u)
    (layout : data = AccountView.dataPtr account)
    (bound : data.toNat + 5000 ≤ 2^64)
    (init : u.readU64 data = 0) (ok : entrypoint input u = .ok () v)
    (h : History (ledger data v) cs t) :
    (claims cs).Nodup ∧ (votes cs).Nodup ∧ votes cs ⊆ claims cs ∧
    t.issued = (claims cs).length * reward.toNat ∧ t.issued ≤ cap.toNat ∧
    (votes cs).length ≤ (claims cs).length ∧ (claims cs).length ≤ 8 := by
  obtain ⟨_,zero,_,_,_,empty⟩ := initEffect parse layout bound init ok
  have start : (ledger data v).issued = 0 := by simp [ledger, zero]
  obtain ⟨cn,vn,eq,lim,num⟩ := boundedIssuance h (by rw [start]; exact Nat.zero_le _)
  have funded : votes cs ⊆ claims cs := by
    intro j spent
    refine (Accounting.funded nativeChange h j spent).resolve_left ?_
    by_cases hj : j < 8
    · simp [ledger, hj, empty j hj]
    · simp [ledger, hj]
  rw [start, Nat.zero_add] at eq
  exact ⟨cn, vn, funded, eq, lim, vn.length_le_of_subset funded, num⟩

def ownedJobs (owns : Pubkey → Bool) (xs : List Call) :=
  claims (xs.filter (fun c => owns c.signer))

theorem ownedSublist (owns : Pubkey → Bool) (xs : List Call) :
    (ownedJobs owns xs).Sublist (claims xs) :=
  (List.filter_sublist.filter _).map _

/-- A coalition limited to k specified jobs can earn at most k shares,
    independently of how many signing keys it uses. -/
theorem coalitionLimit (h : History s cs t) (owns : Pubkey → Bool)
    (tasks : List UInt64) (only : ownedJobs owns cs ⊆ tasks) :
    earnedBy owns cs ≤ tasks.length * reward.toNat := by
  have nd := (Accounting.once nativeChange h 1).sublist (ownedSublist owns cs)
  exact Nat.mul_le_mul_right _ (nd.length_le_of_subset only)

/-- Fix the set of jobs actually won. Repartitioning the winners between
    wallets, reordering calls and interleaving ballots cannot change credit. -/
theorem walletPartitionInvariant {s' t' : Ledger} {cs' : List Call}
    (h : History s cs t) (h' : History s' cs' t')
    (owns owns' : Pubkey → Bool)
    (same : ∀ j, j ∈ ownedJobs owns cs ↔ j ∈ ownedJobs owns' cs') :
    earnedBy owns cs = earnedBy owns' cs' := by
  exact Nat.le_antisymm
    (coalitionLimit h owns (ownedJobs owns' cs') (fun {j} hj => (same j).mp hj))
    (coalitionLimit h' owns' (ownedJobs owns cs) (fun {j} hj => (same j).mpr hj))

/-- An actual parsed successful invocation inhabits the history relation
    and has strictly positive issuance. -/
theorem positiveHistory :
    ∃ (a b : Ledger) (cs : List Call), History a cs b ∧ claims cs = [0] ∧
      a.issued = 0 ∧ b.issued = reward.toNat ∧ a.issued < b.issued := by
  obtain ⟨input,d,ix,account,actor,program,u,v,p,l,z,k,a,i,ok,op,j,start,last⟩ := Example.exampleClaim
  let c : Call := ⟨input,d,ix,account,actor,program,u,v,p,l,z,k,a,i,ok⟩
  have before : c.before.issued = 0 := by simp [c, Call.before, ledger, start]
  have after : c.after.issued = reward.toNat := by simp [c, Call.after, ledger, last]
  refine ⟨c.before, c.after, [c], .step c (.nil _), ?_, before, after, ?_⟩
  · simp [claims, jobs, Call.op, Call.job, c, op, j]
  · rw [before, after]; decide

end Foundra.AuraEarned
