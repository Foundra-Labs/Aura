import Foundra.AuraEarned

set_option warningAsError true

open LeanSVM LeanSVM.Verify
namespace Foundra.AuraEarned

/-- A seat contributes to a mask only for its own circle and recorded choice. -/
def snapshotVote (s : SvmState) (data : Ptr) (job i vote : UInt64) : Bool :=
  let seat := data + snapshotOffset + AuraCouncil.seatsOffset + i * AuraCouncil.seatSize
  s.readU64 (seat + AuraCouncil.circle) == job % 4 + 1 &&
    s.readU64 (seat + (AuraCouncil.ballots + job / 4 * 8)) == vote

private theorem scan (data : Ptr) (job x y n : UInt64) (s t : SvmState) :
    checkReport data job x y n s = .ok () t ↔ t = s ∧
      ∀ i : UInt64, i < n →
        (x >>> i) &&& 1 = (if snapshotVote s data job i 1 then 1 else 0) ∧
        (y >>> i) &&& 1 = (if snapshotVote s data job i 2 then 1 else 0) := by
  induction n using checkReport.induct data x y with
  | case1 n h =>
    rw [checkReport.eq_1, ite_eq_left h]
    have zero : n = 0 := beq_iff_eq.mp h
    simp [zero]
  | case2 n h prev ih =>
    rw [checkReport.eq_1, ite_eq_right h]
    have nonzero : n ≠ 0 := fun e => h (beq_iff_eq.mpr e)
    have one : (1 : UInt64).toNat = 1 := rfl
    have positive : n.toNat ≠ 0 := fun e => nonzero (UInt64.toNat_inj.mp (by rw [e]; rfl))
    have predNat : prev.toNat = n.toNat - 1 := by
      rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)), one]
    have ltLast : prev < n := UInt64.lt_iff_toNat_lt.mpr (by omega)
    simp only [bind_ok_iff, loadU64_ok_iff, require_ok_iff, Bool.and_eq_true, beq_iff_eq]
    constructor
    · rintro ⟨_, _, ⟨rfl, rfl⟩, _, _, ⟨rfl, rfl⟩, _, _, ⟨lastBits, rfl⟩, rest⟩
      obtain ⟨same, previous⟩ := ih.mp rest
      refine ⟨same, ?_⟩
      intro i hi
      by_cases last : i = prev
      · rw [last]
        simpa only [snapshotVote, Bool.and_eq_true, beq_iff_eq] using lastBits
      · rw [UInt64.lt_iff_toNat_lt] at hi
        have ne : i.toNat ≠ prev.toNat := fun e => last (UInt64.toNat_inj.mp e)
        exact previous i (UInt64.lt_iff_toNat_lt.mpr (by omega))
    · rintro ⟨same, exactBits⟩
      refine ⟨_, s, ⟨rfl, rfl⟩, _, s, ⟨rfl, rfl⟩, (), s, ⟨?_, rfl⟩, ?_⟩
      · simpa only [snapshotVote, Bool.and_eq_true, beq_iff_eq] using exactBits prev ltLast
      · exact ih.mpr ⟨same, fun i hi => exactBits i (UInt64.lt_trans hi ltLast)⟩

theorem reportPure {data : Ptr} {job x y n : UInt64} {s t : SvmState}
    (h : checkReport data job x y n s = .ok () t) : t = s :=
  ((scan ..).mp h).1

-- UInt64 shifts reduce the index modulo 64. Seat indices are strictly below
-- that modulus, so the native comparison is exactly a mathematical bit test.
private theorem readBit {i : UInt64} (lt : i.toNat < 64) (w : UInt64) (b : Bool) :
    (w >>> i) &&& 1 = (if b then (1 : UInt64) else 0) ↔
      w.toNat.testBit i.toNat = b := by
  rw [← UInt64.toNat_inj, UInt64.toNat_and, UInt64.toNat_shiftRight, Nat.mod_eq_of_lt lt,
    Nat.testBit_eq_decide_div_mod_eq, Nat.shiftRight_eq_div_pow]
  change _ &&& (1 : Nat) = _ ↔ _
  rw [Nat.and_one_is_mod]
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte, decide_eq_false_iff_not]
    change _ = 0 ↔ _
    omega
  · simp

/-- The native verifier accepts exactly the low 32 yes/no bits of the frozen
poll and circle. The caller enforces canonical high bits and nonempty work. -/
theorem reportExact (data : Ptr) (job x y : UInt64) (s t : SvmState) :
    checkReport data job x y AuraCouncil.seatCount s = .ok () t ↔ t = s ∧
      ∀ i : UInt64, i < AuraCouncil.seatCount →
        x.toNat.testBit i.toNat = snapshotVote s data job i 1 ∧
        y.toNat.testBit i.toNat = snapshotVote s data job i 2 := by
  rw [scan]
  apply and_congr_right
  intro _
  apply forall_congr'
  intro i
  apply forall_congr'
  intro hi
  have lt : i.toNat < 64 :=
    Nat.lt_trans (UInt64.lt_iff_toNat_lt.mp hi) (by decide)
  exact and_congr (readBit lt ..) (readBit lt ..)

private theorem eqOfBits (x y : UInt64) (hx : x ≤ 0xffffffff) (hy : y ≤ 0xffffffff)
    (same : ∀ i : UInt64, i < AuraCouncil.seatCount →
      x.toNat.testBit i.toNat = y.toNat.testBit i.toNat) : x = y := by
  apply UInt64.toNat_inj.mp
  apply Nat.eq_of_testBit_eq
  intro n
  by_cases below : n < 32
  · have count : (UInt64.ofNat n).toNat = n :=
      UInt64.toNat_ofNat_of_lt' (by change n < 2^64; omega)
    have h := same (UInt64.ofNat n) (UInt64.lt_iff_toNat_lt.mpr (by rw [count]; exact below))
    rwa [count] at h
  · have xlt : x.toNat < 2^32 := Nat.lt_succ_of_le (UInt64.le_iff_toNat_le.mp hx)
    have ylt : y.toNat < 2^32 := Nat.lt_succ_of_le (UInt64.le_iff_toNat_le.mp hy)
    have larger : 2^32 ≤ 2^n := Nat.pow_le_pow_right (by decide) (by omega)
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le xlt larger),
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le ylt larger)]

/-- With the width checks used by claim, any two successful reports for the
same job on the same snapshot are identical, regardless of the submitter. -/
theorem reportUnique {data : Ptr} {job x y a b : UInt64} {s t u : SvmState}
    (hx : x ≤ 0xffffffff) (hy : y ≤ 0xffffffff)
    (ha : a ≤ 0xffffffff) (hb : b ≤ 0xffffffff)
    (left : checkReport data job x y AuraCouncil.seatCount s = .ok () t)
    (right : checkReport data job a b AuraCouncil.seatCount s = .ok () u) :
    x = a ∧ y = b := by
  have first := ((reportExact ..).mp left).2
  have second := ((reportExact ..).mp right).2
  exact ⟨eqOfBits _ _ hx ha fun i hi => (first i hi).1.trans (second i hi).1.symm,
    eqOfBits _ _ hy hb fun i hi => (first i hi).2.trans (second i hi).2.symm⟩

/-- Every successful credit requires a canonical, nonempty, verified report. -/
theorem claimReport {data owner : Ptr} {job x y : UInt64} {s t : SvmState}
    (h : claim data owner job x y s = .ok () t) :
    x ≤ 0xffffffff ∧ y ≤ 0xffffffff ∧ (x ||| y) ≠ 0 ∧
      checkReport data job x y AuraCouncil.seatCount s = .ok () s := by
  simp only [claim, bind_ok_iff, loadU64_ok_iff, require_ok_iff, Bool.and_eq_true,
    beq_iff_eq, decide_eq_true_eq, bne_iff_ne] at h
  obtain ⟨_, _, ⟨rfl, rfl⟩, _, _, ⟨_, rfl⟩, _, _, ⟨⟨⟨hx, hy⟩, hn⟩, rfl⟩,
    ⟨⟩, _, report, _⟩ := h
  obtain rfl := reportPure report
  exact ⟨hx, hy, hn, report⟩

/-- Changing the claimant cannot change the report that earns a given job. -/
theorem claimReportUnique {data owner other : Ptr} {job x y a b : UInt64} {s t u : SvmState}
    (left : claim data owner job x y s = .ok () t)
    (right : claim data other job a b s = .ok () u) :
    x = a ∧ y = b := by
  obtain ⟨hx, hy, _, first⟩ := claimReport left
  obtain ⟨ha, hb, _, second⟩ := claimReport right
  exact reportUnique hx hy ha hb first second

/-- At least one seat actually recorded a matching ballot for a credited job. -/
theorem claimWitness {data owner : Ptr} {job x y : UInt64} {s t : SvmState}
    (h : claim data owner job x y s = .ok () t) :
    ∃ i : UInt64, i < AuraCouncil.seatCount ∧
      (snapshotVote s data job i 1 = true ∨ snapshotVote s data job i 2 = true) := by
  obtain ⟨hx, hy, nonempty, report⟩ := claimReport h
  apply Classical.byContradiction
  intro empty
  have zero : checkReport data job 0 0 AuraCouncil.seatCount s = .ok () s := by
    refine (reportExact ..).mpr ⟨rfl, ?_⟩
    intro i hi
    have yes : snapshotVote s data job i 1 ≠ true := fun e => empty ⟨i, hi, .inl e⟩
    have no : snapshotVote s data job i 2 ≠ true := fun e => empty ⟨i, hi, .inr e⟩
    simp [Bool.eq_false_iff.mpr yes, Bool.eq_false_iff.mpr no]
  obtain ⟨rfl, rfl⟩ := reportUnique hx hy (by decide) (by decide) report zero
  exact nonempty rfl

end Foundra.AuraEarned
