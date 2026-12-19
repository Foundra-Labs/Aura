import Foundra.AuraEarnedReport
import LeanSVM.Verify.Footprint

set_option warningAsError true

open LeanSVM LeanSVM.Verify
namespace Foundra.AuraEarned

private theorem jobAddress {data : Ptr} {j : UInt64}
    (bound : data.toNat + 5000 ≤ 2^64) (valid : j < 8) :
    (jobPtr data j).toNat = data.toNat + 104 + j.toNat * 56 := by
  have hj : j.toNat < 8 := UInt64.lt_iff_toNat_lt.mp valid
  rw [jobPtr, UInt64.toNat_add, UInt64.toNat_add, UInt64.toNat_mul]
  change ((data.toNat + 104) % 2^64 + j.toNat * 56 % 2^64) % 2^64 = _
  rw [Nat.mod_eq_of_lt (show data.toNat + 104 < 2^64 by omega),
    Nat.mod_eq_of_lt (show j.toNat * 56 < 2^64 by omega), Nat.mod_eq_of_lt (by omega)]

private theorem otherWord {p q : Ptr} (s : SvmState) (v : UInt64)
    (hp : p.toNat + 8 ≤ 2^64) (hq : q.toNat + 8 ≤ 2^64)
    (sep : p.toNat + 8 ≤ q.toNat ∨ q.toNat + 8 ≤ p.toNat) :
    (s.writeU64 p v).readU64 q = s.readU64 q :=
  readU64_writeU64_disjoint_span s p q v hp hq sep

/-- A successful claim consumes a vacant job. Its reward adds exactly in
    natural numbers, stays within the cap and leaves all other statuses intact. -/
theorem claimEffect {data owner : Ptr} {j x y : UInt64} {s t : SvmState}
    (bound : data.toNat + 5000 ≤ 2^64) (valid : j < 8)
    (run : claim data owner j x y s = .ok () t) :
    s.readU64 (jobPtr data j) = 0 ∧ t.readU64 (jobPtr data j) = 1 ∧
    (t.readU64 (data + issuedOffset)).toNat =
      (s.readU64 (data + issuedOffset)).toNat + reward.toNat ∧
    (t.readU64 (data + issuedOffset)).toNat ≤ cap.toNat ∧
    ∀ k : UInt64, k < 8 → k ≠ j → t.readU64 (jobPtr data k) = s.readU64 (jobPtr data k) := by
  simp only [claim, bind_ok_iff, require_ok_iff, loadU64_ok_iff, storeU64_ok_iff,
    checkedAdd64_ok_iff, beq_iff_eq, decide_eq_true_eq, UInt64.add_zero] at run
  obtain ⟨_,_,⟨rfl,rfl⟩, _,_,⟨empty,rfl⟩, _,_,⟨_,rfl⟩, ⟨⟩,_,report, run⟩ := run
  obtain rfl := reportPure report
  obtain ⟨_,_,⟨rfl,rfl⟩, next,_,⟨_,_,sum,rfl⟩, _,_,⟨within,rfl⟩,
    ⟨⟩,copied,copy, _,_,rfl, _,_,rfl, _,_,rfl, rfl⟩ := run
  have hj : j.toNat < 8 := UInt64.lt_iff_toNat_lt.mp valid
  have slot := jobAddress bound valid
  have issued : (data + issuedOffset).toNat = data.toNat + 8 :=
    u64_add_toNat_noWrap (by change data.toNat + 8 < _; omega)
  refine ⟨empty, ?_, ?_, ?_, ?_⟩
  · simp (disch := omega) only [otherWord, SvmState.readU64_writeU64_same]
  · rw [SvmState.readU64_writeU64_same, sum]
  · rw [SvmState.readU64_writeU64_same]
    exact UInt64.le_iff_toNat_le.mp within
  · intro k hk distinct
    have hk' : k.toNat < 8 := UInt64.lt_iff_toNat_lt.mp hk
    have other := jobAddress bound hk
    have ne : k.toNat ≠ j.toNat := fun eq => distinct (UInt64.toNat_inj.mp eq)
    have addr (off : UInt64) (small : off.toNat ≤ 48) :=
      u64_add_toNat_noWrap (a := jobPtr data j) (b := off) (by omega)
    have a8 : (jobPtr data j + 8).toNat = (jobPtr data j).toNat + 8 := addr 8 (by decide)
    have a40 : (jobPtr data j + 40).toNat = (jobPtr data j).toNat + 40 := addr 40 (by decide)
    have a48 : (jobPtr data j + 48).toNat = (jobPtr data j).toNat + 48 := addr 48 (by decide)
    simp (disch := omega) only [otherWord]
    apply (WritesWithin.pubkeyCopy (jobPtr data j + 8) owner (by omega)).readU64_disjoint_span
      copy (by omega)
    change (jobPtr data j + 8).toNat + 32 ≤ (jobPtr data k).toNat ∨
      (jobPtr data k).toNat + 8 ≤ (jobPtr data j + 8).toNat
    omega

/-- Voting consumes only a previously claimed job. Neither the total
    issuance nor any other job's status changes. -/
theorem castEffect {data owner : Ptr} {j x y : UInt64} {s t : SvmState}
    (bound : data.toNat + 5000 ≤ 2^64) (valid : j < 8)
    (run : cast data owner j x y s = .ok () t) :
    s.readU64 (jobPtr data j) = 1 ∧
    (t.readU64 (jobPtr data j) = 2 ∨ t.readU64 (jobPtr data j) = 3) ∧
    t.readU64 (data + issuedOffset) = s.readU64 (data + issuedOffset) ∧
    ∀ k : UInt64, k < 8 → k ≠ j → t.readU64 (jobPtr data k) = s.readU64 (jobPtr data k) := by
  simp only [cast, bind_ok_iff, require_ok_iff, loadU64_ok_iff, storeU64_ok_iff,
    checkedAdd64_ok_iff, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, UInt64.add_zero] at run
  obtain ⟨_,_,⟨rfl,rfl⟩, _,_,⟨claimed,rfl⟩, ⟨⟩,_,key, _,_,⟨⟨choice,_⟩,rfl⟩,run⟩ := run
  obtain ⟨_,rfl⟩ := (requireKeyEq_ok_iff ..).mp key
  obtain ⟨_,_,⟨_,rfl⟩, _,_,⟨_,rfl⟩, _,_,⟨_,rfl⟩, _,_,⟨_,_,_,rfl⟩,
    _,_,⟨_,_,_,rfl⟩, _,_,⟨_,_,_,rfl⟩, _,_,⟨_,rfl⟩, _,_,rfl, _,_,rfl, _,_,rfl, rfl⟩ := run
  have hj : j.toNat < 8 := UInt64.lt_iff_toNat_lt.mp valid
  have slot := jobAddress bound valid
  have addr (off : UInt64) (small : off.toNat ≤ 32) :=
    u64_add_toNat_noWrap (a := data) (b := off) (by omega)
  have a8 : (data + issuedOffset).toNat = data.toNat + 8 := addr issuedOffset (by decide)
  have a16 : (data + yesOffset).toNat = data.toNat + 16 := addr yesOffset (by decide)
  have a24 : (data + noOffset).toNat = data.toNat + 24 := addr noOffset (by decide)
  have a32 : (data + verdictOffset).toNat = data.toNat + 32 := addr verdictOffset (by decide)
  refine ⟨claimed, ?_, ?_, ?_⟩
  · simp (disch := omega) only [otherWord, SvmState.readU64_writeU64_same]
    rcases choice with rfl | rfl <;> decide
  · simp (disch := omega) only [otherWord]
  · intro k hk distinct
    have hk' : k.toNat < 8 := UInt64.lt_iff_toNat_lt.mp hk
    have other := jobAddress bound hk
    have ne : k.toNat ≠ j.toNat := fun eq => distinct (UInt64.toNat_inj.mp eq)
    simp (disch := omega) only [otherWord]

end Foundra.AuraEarned
