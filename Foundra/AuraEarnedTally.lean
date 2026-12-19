import Foundra.AuraEarned
import LeanSVM.Verify.Specs

set_option warningAsError true

open LeanSVM LeanSVM.Verify
namespace Foundra.AuraEarned

private theorem strict (n : UInt64) :
    PercolatorVote.strictMajority n AuraInfluence.budget AuraInfluence.budget = true ↔
      4 * reward.toNat < n.toNat := by
  simp only [PercolatorVote.strictMajority, PercolatorVote.maxU64, ite_self,
    decide_eq_true_eq, gt_iff_lt, UInt64.lt_iff_toNat_lt]
  rfl

/-- Exactly four rewards is a tie with half the fixed budget, even when
    there are fewer than eight claims. At most one side can pass. -/
theorem verdictThreshold {yes no : UInt64} (within : yes.toNat + no.toNat ≤ cap.toNat) :
    let result := AuraInfluence.verdict yes no
    (result = 1 ↔ 4 * reward.toNat < yes.toNat) ∧
    (result = 2 ↔ 4 * reward.toNat < no.toNat) ∧
    (result = 0 ↔ yes.toNat ≤ 4 * reward.toNat ∧ no.toNat ≤ 4 * reward.toNat) := by
  have budget : cap.toNat = 8 * reward.toNat := rfl
  simp only [AuraInfluence.verdict, strict]
  split
  · simp <;> omega
  · split <;> simp <;> omega

private theorem slotRange {data : Ptr} {j : UInt64}
    (bound : data.toNat + 5000 ≤ 2^64) (valid : j < 8) :
    data.toNat + 104 ≤ (jobPtr data j).toNat ∧ (jobPtr data j).toNat + 8 ≤ 2^64 := by
  have lo : jobsOffset.toNat = 104 := rfl
  have size : jobSize.toNat = 56 := rfl
  have small : j.toNat < 8 := UInt64.lt_iff_toNat_lt.mp valid
  have step : (j * jobSize).toNat = j.toNat * 56 := by
    rw [UInt64.toNat_mul, size, Nat.mod_eq_of_lt (by omega)]
  have start := u64_add_toNat_noWrap (a := data) (b := jobsOffset) (by omega)
  unfold jobPtr
  rw [u64_add_toNat_noWrap (by omega)]
  omega

-- The job status, both counters and the outcome occupy disjoint words.
private theorem readTallies {data : Ptr} {j status yes no : UInt64} {s t : SvmState}
    (bound : data.toNat + 5000 ≤ 2^64) (valid : j < 8)
    (writes : t = (((s.writeU64 (jobPtr data j) status).writeU64 (data + yesOffset) yes).writeU64
       (data + noOffset) no).writeU64 (data + verdictOffset)
        (AuraInfluence.verdict yes no)) :
    t.readU64 (data + yesOffset) = yes ∧ t.readU64 (data + noOffset) = no ∧
    t.readU64 (data + issuedOffset) = s.readU64 (data + issuedOffset) ∧
    t.readU64 (data + verdictOffset) = AuraInfluence.verdict yes no := by
  obtain ⟨start, fit⟩ := slotRange bound valid
  have addr (off : UInt64) (small : off.toNat ≤ 32) :=
    u64_add_toNat_noWrap (a := data) (b := off) (by omega)
  have issued : (data + issuedOffset).toNat = data.toNat + 8 := addr issuedOffset (by decide)
  have first : (data + yesOffset).toNat = data.toNat + 16 := addr yesOffset (by decide)
  have second : (data + noOffset).toNat = data.toNat + 24 := addr noOffset (by decide)
  have final : (data + verdictOffset).toNat = data.toNat + 32 := addr verdictOffset (by decide)
  have later {p q : Ptr} (st : SvmState) (v : UInt64)
      (inBounds : p.toNat + 8 ≤ 2^64) (apart : q.toNat + 8 ≤ p.toNat) :
      (st.writeU64 p v).readU64 q = st.readU64 q :=
    readU64_writeU64_disjoint_span st p q v inBounds (by omega) (Or.inr apart)
  subst t
  simp (disch := omega) only [later, SvmState.readU64_writeU64_same, and_self]

/-- Each successful ballot adds one whole reward to exactly one side,
    leaves issuance unchanged, and stores the strict fixed-budget verdict.
    The counter equations hold in natural numbers without modular wrap. -/
theorem castTally {data owner : Ptr} {j x y : UInt64} {s t : SvmState}
    (bound : data.toNat + 5000 ≤ 2^64) (valid : j < 8)
    (run : cast data owner j x y s = .ok () t) :
    let yes := t.readU64 (data + yesOffset)
    let no := t.readU64 (data + noOffset)
    let issued := t.readU64 (data + issuedOffset)
    let result := t.readU64 (data + verdictOffset)
    (x = 1 ∨ x = 2) ∧ y = 0 ∧
    yes.toNat = (s.readU64 (data + yesOffset)).toNat + (if x = 1 then reward.toNat else 0) ∧
    no.toNat = (s.readU64 (data + noOffset)).toNat + (if x = 2 then reward.toNat else 0) ∧
    issued = s.readU64 (data + issuedOffset) ∧
    yes.toNat + no.toNat ≤ issued.toNat ∧ issued.toNat ≤ cap.toNat ∧
    result = AuraInfluence.verdict yes no ∧
    (result = 1 ↔ 4 * reward.toNat < yes.toNat) ∧
    (result = 2 ↔ 4 * reward.toNat < no.toNat) ∧
    (result = 0 ↔ yes.toNat ≤ 4 * reward.toNat ∧ no.toNat ≤ 4 * reward.toNat) := by
  simp only [cast, bind_ok_iff, require_ok_iff, loadU64_ok_iff, storeU64_ok_iff,
    checkedAdd64_ok_iff, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq,
    UInt64.add_zero, UInt64.le_iff_toNat_le] at run
  obtain ⟨_,_,⟨rfl,rfl⟩, _,_,⟨_,rfl⟩, ⟨⟩,_,key, _,_,⟨⟨choice,zero⟩,rfl⟩,
    _,_,⟨rfl,rfl⟩, _,_,⟨rfl,rfl⟩, _,_,⟨rfl,rfl⟩, yes,_,⟨_,_,addYes,rfl⟩,
    no,_,⟨_,_,addNo,rfl⟩, _,_,⟨_,_,sum,rfl⟩, _,_,⟨⟨enough,capped⟩,rfl⟩,
    _,_,rfl, _,_,rfl, _,_,rfl,writes⟩ := run
  obtain ⟨_,rfl⟩ := (requireKeyEq_ok_iff ..).mp key
  rw [sum] at enough
  obtain ⟨first,second,issued,stored⟩ := readTallies bound valid writes
  dsimp only
  rw [first, second, issued, stored]
  refine ⟨choice,zero,?_,?_,rfl,enough,capped,rfl,verdictThreshold (Nat.le_trans enough capped)⟩
  · rw [apply_ite UInt64.toNat] at addYes
    exact addYes
  · rw [apply_ite UInt64.toNat] at addNo
    exact addNo

end Foundra.AuraEarned
