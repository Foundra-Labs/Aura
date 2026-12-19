import Foundra.AuraObserveMarket

/-! Correspondence between the actual nine word loads and integer counts.
    An absent row is zero. Every other code differing from the true
    outcome counts as an error, including an erroneous tie. -/
set_option warningAsError true
open LeanSVM
namespace Foundra.AuraObserveMarket
open AuraObserveEvent (choose point votes tally)
open DirectRange (paidYes paidNo)
open AuraChallengeMarket (refundedDispute)

abbrev word (s : SvmState) (account : AccountView) (offset : UInt64) :=
  s.readU64 (account + (ABI.accDataOffset + offset))

def rows (s : SvmState) (e : AccountView) : List UInt64 :=
  [word s e 384, word s e 416, word s e 448, word s e 480, word s e 512,
   word s e 544, word s e 576, word s e 608, word s e 640]

def resolve (r : List UInt64) :=
  choose (UInt64.ofNat (r.count paidYes)) (UInt64.ofNat (r.count paidNo))
    (UInt64.ofNat (r.count refundedDispute))

def ruling (s : SvmState) (e : AccountView) := resolve (rows s e)

theorem votesExact (s : SvmState) (e k : UInt64) :
    votes e k s = .ok (UInt64.ofNat ((rows s e).count k)) s := by
  have pt (a : UInt64) :
      UInt64.ofNat (if a == k then 1 else 0) = point a k := by
    unfold point
    split <;> rfl
  simp only [votes, AccountView.readDataU64, rawLoadU64, bind, SolanaM.bind, pure,
    SolanaM.pure, rows, word, List.count_cons, List.count_nil, Nat.zero_add,
    UInt64.ofNat_add, pt, SvmStep.ok.injEq, and_true]
  ac_rfl

theorem tallyExact (s : SvmState) (e : AccountView) :
    tally e s = .ok (ruling s e) s := by
  simp only [tally,bind,SolanaM.bind,votesExact]
  rfl

def errors (r : List UInt64) (w : UInt64) : Nat :=
  r.length - r.count 0 - r.count w

def outcome (w : UInt64) : Prop := w = paidYes ∨ w = paidNo ∨ w = refundedDispute

variable {r : List UInt64} {w k : UInt64}

theorem rival (nonzero : k ≠ 0) (actual : w ≠ 0) (diff : k ≠ w) :
    r.count k ≤ errors r w := by
  have disjoint : r.count 0 + r.count w + r.count k ≤ r.length := by
    induction r with
    | nil => simp
    | cons a r ih =>
      simp only [List.count_cons, List.length_cons, beq_iff_eq]
      split <;> split <;> split <;> first | omega | grind
  unfold errors
  omega

theorem rule (nine : r.length = 9) :
    resolve r =
    if 4 ≤ r.count paidYes ∧ r.count paidNo < 4 ∧ r.count refundedDispute < 4 then paidYes
    else if 4 ≤ r.count paidNo ∧ r.count paidYes < 4 ∧ r.count refundedDispute < 4 then paidNo
    else if 4 ≤ r.count refundedDispute ∧ r.count paidYes < 4 ∧ r.count paidNo < 4 then refundedDispute
    else 0 := by
  have small (k : UInt64) : (UInt64.ofNat (r.count k)).toNat = r.count k := by
    have le : r.count k ≤ r.length := List.count_le_length
    rw [UInt64.toNat_ofNat',Nat.mod_eq_of_lt (by omega)]
  simp only [resolve,choose,Bool.and_eq_true,decide_eq_true_eq,ge_iff_le,
    UInt64.le_iff_toNat_le,UInt64.lt_iff_toNat_lt,small,UInt64.toNat_ofNat,
    show 4 % 2 ^ 64 = 4 by decide, and_assoc]

theorem tieIff (nine : r.length = 9) (done : resolve r ≠ 0) :
    resolve r = refundedDispute ↔ 4 ≤ r.count refundedDispute := by
  rw [rule nine] at *
  split <;> simp_all [paidYes,paidNo,refundedDispute] <;> grind

/-- Safety does not require an availability bound. Even a single wrong
    certificate requires at least four wrong observation positions. -/
theorem correct (nine : r.length = 9) (valid : outcome w)
    (bounded : errors r w ≤ 3) (done : resolve r ≠ 0) : resolve r = w := by
  have nz : w ≠ 0 := by rcases valid with rfl|rfl|rfl <;> decide
  have only (v : UInt64) (ne : v ≠ 0) (cert : 4 ≤ r.count v) : v = w := by
    by_cases eq : v = w
    · exact eq
    · have lim := @rival r w v ne nz eq
      omega
  rw [rule nine] at done ⊢
  split
  · exact only _ (by decide) (by grind)
  split
  · exact only _ (by decide) (by grind)
  split
  · exact only _ (by decide) (by grind)
  · grind

/-- Four correct observations suffice even if more than two are absent. -/
theorem enough (nine : r.length = 9) (valid : outcome w)
    (bounded : errors r w ≤ 3) (seen : 4 ≤ r.count w) : resolve r = w := by
  have nz : w ≠ 0 := by rcases valid with rfl|rfl|rfl <;> decide
  have few (k : UInt64) (ne : k ≠ 0) (diff : k ≠ w) : r.count k < 4 :=
    Nat.lt_succ_of_le (Nat.le_trans (rival ne nz diff) bounded)
  rw [rule nine]
  rcases valid with rfl|rfl|rfl
  · rw [ite_eq_left ⟨seen, few _ (by decide) (by decide), few _ (by decide) (by decide)⟩]
  · have y := few paidYes (by decide) (by decide)
    have t := few refundedDispute (by decide) (by decide)
    simp [seen, t, y, Nat.not_le.mpr y]
  · have y := few paidYes (by decide) (by decide)
    have n := few paidNo (by decide) (by decide)
    simp [seen, y, n, Nat.not_le.mpr y, Nat.not_le.mpr n]

theorem available (nine : r.length = 9) (valid : outcome w)
    (bounded : errors r w ≤ 3) (missing : r.count 0 ≤ 2) : resolve r = w := by
  apply enough nine valid bounded
  unfold errors at bounded
  omega

theorem unresolved (nine : r.length = 9) :
    resolve r = 0 ↔
      (r.count paidYes < 4 ∧ r.count paidNo < 4 ∧ r.count refundedDispute < 4) ∨
      (4 ≤ r.count paidYes ∧ 4 ≤ r.count paidNo) ∨
      (4 ≤ r.count paidYes ∧ 4 ≤ r.count refundedDispute) ∨
      (4 ≤ r.count paidNo ∧ 4 ≤ r.count refundedDispute) := by
  rw [rule nine]
  unfold paidYes paidNo refundedDispute
  split <;> grind

end Foundra.AuraObserveMarket
