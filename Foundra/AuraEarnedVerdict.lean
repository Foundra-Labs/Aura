import Foundra.AuraEarnedBound
import Foundra.AuraEarnedFrame

set_option warningAsError true

open LeanSVM LeanSVM.Verify
namespace Foundra.AuraEarned

def Call.choice (c : Call) := c.s.readU64 (c.ix + 16)

/-- The jobs in all successful cast instructions for this side, in order. -/
def ballotsFor (side : UInt64) (cs : List Call) :=
  votes (cs.filter fun c => c.choice == side)

variable {s t : Ledger} {cs : List Call}

theorem ballotsDistinct (h : History s cs t) (side : UInt64) :
    (ballotsFor side cs).Nodup := by
  have sub : (ballotsFor side cs).Sublist (votes cs) :=
    (List.filter_sublist.filter _).map _
  exact sub.nodup (Accounting.once nativeChange h 2)

private theorem ballotsCons (c : Call) (rest : List Call) (side : UInt64) :
    (ballotsFor side (c :: rest)).length * reward.toNat =
      (ballotsFor side rest).length * reward.toNat +
        (if c.op = 2 ∧ c.choice = side then reward.toNat else 0) := by
  by_cases choice : c.choice = side <;> by_cases kind : c.op = 2 <;>
    simp [ballotsFor, votes, jobsCons, choice, kind, Nat.succ_mul]

/-- From any consistent starting tally, accepted calls add exactly one reward
    per vote on each side. A claim preserves both counters and the verdict. -/
theorem tallyHistory (h : History s cs t)
    (within : s.yes.toNat + s.no.toNat ≤ cap.toNat)
    (consistent : s.result = AuraInfluence.verdict s.yes s.no) :
    t.yes.toNat = s.yes.toNat + (ballotsFor 1 cs).length * reward.toNat ∧
    t.no.toNat = s.no.toNat + (ballotsFor 2 cs).length * reward.toNat ∧
    t.yes.toNat + t.no.toNat ≤ cap.toNat ∧
    t.result = AuraInfluence.verdict t.yes t.no := by
  induction h with
  | nil =>
    exact ⟨by simp [ballotsFor, votes, jobs], by simp [ballotsFor, votes, jobs],
      within, consistent⟩
  | @step c rest last tail ih =>
    rw [ballotsCons, ballotsCons]
    obtain ⟨valid, action⟩ := entryEffect c.parse c.layout c.init c.ok
    rcases action with ⟨kind, run⟩ | ⟨kind, run⟩
    · obtain ⟨_, yes, no, result⟩ := claimFrame c.bound valid run
      change c.after.yes = c.before.yes at yes
      change c.after.no = c.before.no at no
      change c.after.result = c.before.result at result
      change c.op = 1 at kind
      have next := ih (by rwa [yes, no]) (by rwa [result, yes, no])
      simpa [kind, yes, no] using next
    · obtain ⟨_, _, yes, no, _, total, capped, result, _⟩ := castTally c.bound valid run
      change c.after.yes.toNat = c.before.yes.toNat +
        (if c.choice = 1 then reward.toNat else 0) at yes
      change c.after.no.toNat = c.before.no.toNat +
        (if c.choice = 2 then reward.toNat else 0) at no
      change c.op = 2 at kind
      obtain ⟨a, b, final⟩ := ih (Nat.le_trans total capped) result
      simp only [kind, true_and]
      exact ⟨by omega, by omega, final⟩

/-- The fixed eight-job denominator needs five distinct jobs on one side.
    With at most four on both sides, the stored advisory verdict stays open. -/
theorem verdictHistory (h : History s cs t)
    (yes : s.yes = 0) (no : s.no = 0) (result : s.result = 0) :
    (t.result = 1 ↔ 5 ≤ (ballotsFor 1 cs).length) ∧
    (t.result = 2 ↔ 5 ≤ (ballotsFor 2 cs).length) ∧
    (t.result = 0 ↔ (ballotsFor 1 cs).length ≤ 4 ∧ (ballotsFor 2 cs).length ≤ 4) := by
  obtain ⟨a, b, within, verdict⟩ :=
    tallyHistory h (by rw [yes, no]; decide) (by rw [result, yes, no]; decide)
  rw [verdict]
  obtain ⟨one, two, zero⟩ := verdictThreshold within
  rw [one, two, zero, a, b, yes, no]
  rw [show reward.toNat = 36028797018963968 from rfl, show (0 : UInt64).toNat = 0 from rfl]
  omega

/-- Native initialization supplies all three initial zeroes. -/
theorem verdictFromInitialization {input data ix account board program : Ptr} {u v : SvmState}
    (parse : Input.parse2 input u = .ok (account,board,(⟨ix,64⟩ : LeanSVM.ByteSlice),program) u)
    (layout : data = AccountView.dataPtr account)
    (bound : data.toNat + 5000 ≤ 2^64)
    (init : u.readU64 data = 0) (ok : entrypoint input u = .ok () v)
    (h : History (ledger data v) cs t) :
    (t.result = 1 ↔ 5 ≤ (ballotsFor 1 cs).length) ∧
    (t.result = 2 ↔ 5 ≤ (ballotsFor 2 cs).length) ∧
    (t.result = 0 ↔ (ballotsFor 1 cs).length ≤ 4 ∧ (ballotsFor 2 cs).length ≤ 4) := by
  obtain ⟨_, _, yes, no, result, _⟩ := initEffect parse layout bound init ok
  exact verdictHistory h yes no result

end Foundra.AuraEarned
