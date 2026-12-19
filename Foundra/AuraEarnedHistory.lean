import Foundra.AuraEarned
import LeanSVM.Verify.Memory

set_option warningAsError true
open LeanSVM LeanSVM.Verify
namespace Foundra.AuraEarned

/-- Successful post-initialization invocation. The actor may vary on every
    call. The program itself must accept the serialized instruction. -/
structure Call where
  input : Ptr
  data : Ptr
  ix : Ptr
  account : Ptr
  actor : Ptr
  program : Ptr
  s : SvmState
  t : SvmState
  parse : Input.parse2 input s =
    .ok (account, actor, (⟨ix, 64⟩ : LeanSVM.ByteSlice), program) s
  layout : data = AccountView.dataPtr account
  bound : data.toNat + 5000 ≤ 2^64
  keyBound : (AccountView.keyPtr actor).toNat + 32 ≤ 2^64
  apart : data.toNat + 5000 ≤ (AccountView.keyPtr actor).toNat ∨
          (AccountView.keyPtr actor).toNat + 32 ≤ data.toNat
  init : s.readU64 data = 1
  ok : entrypoint input s = .ok () t

structure Ledger where
  issued : Nat
  phase : UInt64 → Nat
  owner : UInt64 → Pubkey
  yes : UInt64
  no : UInt64
  result : UInt64

/-- Track all eight status and owner entries, issued weight, tallies and verdict.
    Calls may be serialized at different addresses on successive invocations. -/
def ledger (d : Ptr) (s : SvmState) : Ledger where
  issued := (s.readU64 (d + issuedOffset)).toNat
  phase := fun j => if j < 8 then (s.readU64 (jobPtr d j)).toNat else 0
  owner := fun j => if j < 8 then readPubkey s (jobPtr d j + 8) else Pubkey.zero
  yes := s.readU64 (d + yesOffset)
  no := s.readU64 (d + noOffset)
  result := s.readU64 (d + verdictOffset)

def Call.before (c : Call) := ledger c.data c.s
def Call.after (c : Call) := ledger c.data c.t
def Call.op (c : Call) := c.s.readU64 c.ix
def Call.job (c : Call) := c.s.readU64 (c.ix + 8)
def Call.signer (c : Call) := readPubkey c.s (AccountView.keyPtr c.actor)

inductive History : Ledger → List Call → Ledger → Prop where
  | nil (s : Ledger) : History s [] s
  | step (c : Call) {cs : List Call} {last : Ledger}
      (tail : History c.after cs last) : History c.before (c :: cs) last

/-- Read every accepted instruction of the selected kind, without deduplication. -/
def jobs (op : UInt64) (cs : List Call) : List UInt64 :=
  (cs.filter (fun c => c.op == op)).map Call.job

def claims := jobs 1
def votes := jobs 2

/-- All observed contribution wallets in a coalition may be grouped
    together. Neither a new signer nor a different ordering earns a bonus. -/
def earnedBy (owns : Pubkey → Bool) (cs : List Call) :=
  (claims (cs.filter (fun c => owns c.signer))).length * reward.toNat

/-- Local facts about the native program established separately. The phase
    0 means unclaimed, 1 earned, 2 or 3 spent. -/
structure Change (c : Call) : Prop where
  valid : c.job < 8
  other : ∀ k, k ≠ c.job → c.after.phase k = c.before.phase k
  action : (c.op = 1 ∧ c.before.phase c.job = 0 ∧ c.after.phase c.job = 1 ∧
      c.after.issued = c.before.issued + reward.toNat ∧ c.after.issued ≤ cap.toNat) ∨
    (c.op = 2 ∧ c.before.phase c.job = 1 ∧ 2 ≤ c.after.phase c.job ∧
      c.after.issued = c.before.issued)

variable {s t : Ledger} {cs : List Call}

theorem jobsCons (op : UInt64) (c : Call) (rest : List Call) :
    jobs op (c :: rest) =
      if c.op = op then c.job :: jobs op rest else jobs op rest := by
  by_cases h : c.op = op <;> simp [jobs, h]

namespace Accounting
variable (native : ∀ c : Call, Change c)
include native

/-- A completed action excludes every later action of the same kind on
    that slot, even if the instruction uses a different signer. -/
theorem past (h : History s cs t) (op j : UInt64) (done : op.toNat ≤ s.phase j) :
    j ∉ jobs op cs := by
  induction h with
  | nil => simp [jobs]
  | step c tail ih =>
    have step := native c
    have monotone : c.before.phase j ≤ c.after.phase j := by
      by_cases same : j = c.job
      · subst j
        rcases step.action with ⟨_,a,b,_⟩ | ⟨_,a,b,_⟩ <;> omega
      · rw [step.other j same]; exact Nat.le_refl _
    have absent := ih (Nat.le_trans done monotone)
    rw [jobsCons]
    split
    · rename_i eq
      have neq : j ≠ c.job := by
        intro same
        rw [same, ← eq] at done
        rcases step.action with ⟨kind,initial,_⟩ | ⟨kind,initial,_⟩
        · rw [kind,initial] at done
          exact (by decide : ¬(1 : UInt64).toNat ≤ 0) done
        · rw [kind,initial] at done
          exact (by decide : ¬(2 : UInt64).toNat ≤ 1) done
      simp [neq, absent]
    · exact absent

theorem once (h : History s cs t) (op : UInt64) : (jobs op cs).Nodup := by
  induction h with
  | nil => exact List.nodup_nil
  | step c tail ih =>
    rw [jobsCons]
    split
    · rename_i eq
      apply List.nodup_cons.mpr
      refine ⟨past native tail op c.job ?_, ih⟩
      rw [← eq]
      rcases (native c).action with ⟨kind,_,post,_⟩ | ⟨kind,_,post,_⟩
      · rw [kind, post]; decide
      · rw [kind]; exact post
    · exact ih

theorem exactAmount (h : History s cs t) (bounded : s.issued ≤ cap.toNat) :
    t.issued = s.issued + (claims cs).length * reward.toNat ∧ t.issued ≤ cap.toNat := by
  induction h with
  | nil => exact ⟨by simp [claims, jobs], bounded⟩
  | @step c rest last tail ih =>
    unfold claims
    rw [jobsCons]
    rcases (native c).action with ⟨op,_,_,inc,lim⟩ | ⟨op,_,_,same⟩
    · obtain ⟨eq, capOK⟩ := ih lim
      unfold claims at eq
      rw [ite_eq_left op, List.length_cons, Nat.succ_mul]
      exact ⟨by omega, capOK⟩
    · obtain ⟨eq, capOK⟩ := ih (same ▸ bounded)
      unfold claims at eq
      rw [ite_eq_right (show c.op ≠ 1 by rw [op]; decide)]
      exact ⟨by omega, capOK⟩

/-- Every consumed job was available at the start or first earned in
    this history. A correct report must precede its first ballot. -/
theorem funded (h : History s cs t) (j : UInt64) (spent : j ∈ votes cs) :
    s.phase j = 1 ∨ j ∈ claims cs := by
  induction h with
  | nil => contradiction
  | @step c rest last tail ih =>
    unfold votes at spent
    unfold claims
    rw [jobsCons] at spent ⊢
    by_cases same : j = c.job
    · subst j
      rcases (native c).action with ⟨kind,_⟩ | ⟨_,was,_⟩
      · right; rw [ite_eq_left kind]; exact List.mem_cons_self
      · exact .inl was
    · have later : j ∈ votes rest := by
        split at spent
        · exact (List.mem_cons.mp spent).resolve_left same
        · exact spent
      rcases ih later with already | here
      · exact .inl (((native c).other j same).symm.trans already)
      · right
        split
        · exact List.mem_cons_of_mem _ here
        · exact here
end Accounting
end Foundra.AuraEarned
