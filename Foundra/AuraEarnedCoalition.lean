import Foundra.AuraEarnedBound
import Foundra.AuraEarnedOwner

set_option warningAsError true

open LeanSVM LeanSVM.Verify
namespace Foundra.AuraEarned

/-- The only call that can replace a job owner is the successful claim.
    All later ballots for that job must come from the recorded signer. -/
theorem ownerEffect (c : Call) :
    (∀ j, j ≠ c.job → c.after.owner j = c.before.owner j) ∧
    ((c.op = 1 ∧ c.after.owner c.job = c.signer) ∨
     (c.op = 2 ∧ c.before.owner c.job = c.signer ∧
      c.after.owner c.job = c.before.owner c.job)) := by
  obtain ⟨valid,run⟩ := entryEffect c.parse c.layout c.init c.ok
  change c.job < 8 at valid
  have other : (∀ j, j < 8 → j ≠ c.job →
      readPubkey c.t (jobPtr c.data j + 8) = readPubkey c.s (jobPtr c.data j + 8)) →
      ∀ j, j ≠ c.job → c.after.owner j = c.before.owner j := by
    intro frame j ne
    by_cases hj : j < 8
    · simp [Call.before, Call.after, ledger, hj, frame j hj ne]
    · simp [Call.before, Call.after, ledger, hj]
  rcases run with ⟨kind,run⟩ | ⟨kind,run⟩
  · obtain ⟨paid,frame⟩ := claimOwner c.bound valid c.keyBound c.apart run
    refine ⟨other frame, .inl ⟨kind, ?_⟩⟩
    simp [Call.after, ledger, valid, paid, Call.signer]
  · have signer := (castOwner run).2
    have frame := castPreservesOwners c.bound valid run
    refine ⟨other (fun j hj _ => frame j hj), .inr ⟨kind, ?_, ?_⟩⟩
    · change readPubkey c.s (jobPtr c.data c.job + 8) = _ at signer
      simp [Call.before, ledger, valid, signer, Call.signer]
    · simp [Call.before, Call.after, ledger, valid, frame c.job valid]

variable {s t : Ledger} {cs : List Call}

def ballotsBy (owns : Pubkey → Bool) (xs : List Call) :=
  votes (xs.filter (fun c => owns c.signer))

theorem selectedCons (owns : Pubkey → Bool) (op : UInt64) (c : Call) (rest : List Call) :
    jobs op ((c :: rest).filter (fun x => owns x.signer)) =
      if owns c.signer = true ∧ c.op = op then
        c.job :: jobs op (rest.filter (fun x => owns x.signer))
      else jobs op (rest.filter (fun x => owns x.signer)) := by
  cases h : owns c.signer <;> simp [h, jobsCons]

theorem votedByOwner (h : History s cs t) (owns : Pubkey → Bool)
    (j : UInt64) (spent : j ∈ ballotsBy owns cs) :
    (s.phase j = 1 ∧ owns (s.owner j) = true) ∨ j ∈ ownedJobs owns cs := by
  induction h with
  | nil => contradiction
  | @step c rest last tail ih =>
    unfold ballotsBy votes at spent
    unfold ownedJobs claims
    rw [selectedCons] at spent ⊢
    obtain ⟨frame,action⟩ := ownerEffect c
    have step := nativeChange c
    by_cases same : j = c.job
    · subst j
      rcases action with ⟨op,paid⟩ | ⟨op,signer,_⟩
      · have later : c.job ∈ ballotsBy owns rest := by simpa [ballotsBy,votes,op] using spent
        right
        rcases ih later with ⟨_,yes⟩ | earned
        · rw [paid] at yes
          rw [ite_eq_left ⟨yes,op⟩]; exact List.mem_cons_self
        · split
          · exact List.mem_cons_of_mem _ earned
          · exact earned
      · obtain ⟨pre,post⟩ : c.before.phase c.job = 1 ∧ 2 ≤ c.after.phase c.job := by
          rcases step.action with ⟨one,_⟩ | ⟨_,a,b,_⟩
          · rw [one] at op; contradiction
          exact ⟨a,b⟩
        have absent := Accounting.past nativeChange tail 2 c.job post
        have sub : (ballotsBy owns rest).Sublist (votes rest) :=
          (List.filter_sublist.filter _).map _
        have noLater : c.job ∉ ballotsBy owns rest := fun hj => absent (sub.subset hj)
        left
        refine ⟨pre, ?_⟩
        rw [signer]
        split at spent
        · exact (by assumption : owns c.signer = true ∧ c.op = 2).1
        · exact False.elim (noLater spent)
    · have later : j ∈ ballotsBy owns rest := by
        split at spent
        · exact (List.mem_cons.mp spent).resolve_left same
        · exact spent
      rcases ih later with ⟨pre,signer⟩ | earned
      · rw [frame j same] at signer
        exact .inl ⟨(step.other j same).symm.trans pre,signer⟩
      · right
        split
        · exact List.mem_cons_of_mem _ earned
        · exact earned

/-- A coalition of arbitrarily many signers can spend only the weight
    those very signers earned. This includes any regrouping of addresses. -/
theorem spendingBound (h : History s cs t) (empty : ∀ j, s.phase j = 0)
    (start : s.issued = 0) (owns : Pubkey → Bool) :
    ballotsBy owns cs ⊆ ownedJobs owns cs ∧
    (ballotsBy owns cs).length * reward.toNat ≤ earnedBy owns cs ∧
    earnedBy owns cs ≤ t.issued ∧ t.issued ≤ cap.toNat := by
  have sub : ballotsBy owns cs ⊆ ownedJobs owns cs := by
    intro j spent
    exact (votedByOwner h owns j spent).resolve_left (by simp [empty])
  obtain ⟨_,vn,eq,lim,_⟩ := boundedIssuance h (by rw [start]; exact Nat.zero_le _)
  have ss : (ballotsBy owns cs).Sublist (votes cs) := (List.filter_sublist.filter _).map _
  have n := (vn.sublist ss).length_le_of_subset sub
  refine ⟨sub, Nat.mul_le_mul_right _ n, ?_, lim⟩
  rw [eq, start, Nat.zero_add]
  exact coalitionLimit h owns (claims cs) (ownedSublist owns cs).subset

end Foundra.AuraEarned
