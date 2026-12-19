import Foundra.AuraEarnedReport
import LeanSVM.Verify.Footprint

set_option warningAsError true

open LeanSVM LeanSVM.Verify
namespace Foundra.AuraEarned

/-- These are the fixed inputs to a round. The snapshot equality covers
    every byte of the copied Council board, including all ballot data. -/
structure RecordFrame (data : Ptr) (s t : SvmState) : Prop where
  version : t.readU64 data = s.readU64 data
  board : readPubkey t (data + boardOffset) = readPubkey s (data + boardOffset)
  proposal : readPubkey t (data + proposalOffset) = readPubkey s (data + proposalOffset)
  snapshot : memEqRange t.mem s.mem (data + snapshotOffset) AuraCouncil.boardSize

private theorem slotBounds {data : Ptr} {j : UInt64}
    (bound : data.toNat + 5000 ≤ 2^64) (valid : j < 8) :
    data.toNat + 104 ≤ (jobPtr data j).toNat ∧
    (jobPtr data j).toNat + 56 ≤ data.toNat + 552 := by
  have hj : j.toNat < 8 := UInt64.lt_iff_toNat_lt.mp valid
  have stride : (j * jobSize).toNat = j.toNat * 56 := by
    rw [UInt64.toNat_mul]
    exact Nat.mod_eq_of_lt (by change j.toNat * 56 < 2^64; omega)
  have base : (data + jobsOffset).toNat = data.toNat + 104 :=
    u64_add_toNat_noWrap (by change data.toNat + 104 < 2^64; omega)
  rw [jobPtr, u64_add_toNat_noWrap (by omega)]
  omega

private theorem afterRead {α : Type} {read : SolanaM α} {step : α → SolanaM Unit}
    {region : Ptr → Prop} (pureRead : PureM read)
    (rest : ∀ a, WritesWithin region (step a)) : WritesWithin region (read >>= step) :=
  WritesWithin.bind (WritesWithin.of_pureM_any _ pureRead) rest

/-- A claim can change only the issuance counter and its own 56-byte job. -/
theorem claimWrites {data owner : Ptr} {j x y : UInt64}
    (bound : data.toNat + 5000 ≤ 2^64) (valid : j < 8) :
    WritesWithin (fun p => inSpan (data + issuedOffset) 8 p ∨ inSpan (jobPtr data j) jobSize p)
      (claim data owner j x y) := by
  let slot := jobPtr data j
  let region := fun p => inSpan (data + issuedOffset) 8 p ∨ inSpan slot jobSize p
  have fits : slot.toNat + 56 ≤ 2^64 := Nat.le_trans (slotBounds bound valid).2 (by omega)
  have write (off value : UInt64) (inside : off.toNat + 8 ≤ 56) :
      WritesWithin region (storeU64 slot off value) := by
    have addr := u64_add_toNat_noWrap (a := slot) (b := off) (by omega)
    refine WritesWithin.weaken ?_ (WritesWithin.storeU64 slot off value (by omega))
    exact fun _ hp => .inr (inSpan_sub_offset (by omega) inside hp)
  have copy : WritesWithin region (pubkeyCopy (slot + 8) owner) := by
    have addr : (slot + 8).toNat = slot.toNat + 8 :=
      u64_add_toNat_noWrap (by change slot.toNat + 8 < _; omega)
    refine WritesWithin.weaken ?_ (WritesWithin.pubkeyCopy _ _ (by omega))
    exact fun _ hp => .inr (inSpan_sub_offset (by change slot.toNat + 8 < _; omega) (by decide) hp)
  have issue (value : UInt64) : WritesWithin region (storeU64 data issuedOffset value) := by
    have addr : (data + issuedOffset).toNat = data.toNat + 8 :=
      u64_add_toNat_noWrap (by change data.toNat + 8 < _; omega)
    exact WritesWithin.weaken (fun _ hp => Or.inl hp) (WritesWithin.storeU64 _ _ _ (by omega))
  have read : PureM (checkReport data j x y AuraCouncil.seatCount) :=
    fun _ ⟨⟩ _ h => reportPure h
  unfold claim
  exact afterRead (PureM.loadU64 _ _) fun _ =>
    afterRead (PureM.require _ _) fun _ =>
    afterRead (PureM.require _ _) fun _ =>
    afterRead read fun _ =>
    afterRead (PureM.loadU64 _ _) fun _ =>
    afterRead (PureM.checkedAdd64 _ _) fun next =>
    afterRead (PureM.require _ _) fun _ =>
    WritesWithin.bind copy fun _ =>
    WritesWithin.bind (write 40 x (by decide)) fun _ =>
    WritesWithin.bind (write 48 y (by decide)) fun _ =>
    WritesWithin.bind (write 0 1 (by decide)) fun _ => issue next

/-- A vote can change only the three tally and verdict words and its own
    status word. The stored owner and report remain byte-for-byte intact. -/
theorem castWrites {data owner : Ptr} {j x y : UInt64}
    (bound : data.toNat + 5000 ≤ 2^64) (valid : j < 8) :
    WritesWithin (fun p => inSpan (data + yesOffset) 24 p ∨ inSpan (jobPtr data j) 8 p)
      (cast data owner j x y) := by
  let slot := jobPtr data j
  let region := fun p => inSpan (data + yesOffset) 24 p ∨ inSpan slot 8 p
  have fits : slot.toNat + 56 ≤ 2^64 := Nat.le_trans (slotBounds bound valid).2 (by omega)
  have status : WritesWithin region (storeU64 slot 0 (x + 1)) := by
    refine WritesWithin.weaken ?_ (WritesWithin.storeU64 _ _ _ (by rw [UInt64.add_zero]; omega))
    intro p hp
    rw [UInt64.add_zero] at hp
    exact .inr hp
  have write (off value : UInt64) (inside : 16 ≤ off.toNat ∧ off.toNat ≤ 32) :
      WritesWithin region (storeU64 data off value) := by
    have base : (data + yesOffset).toNat = data.toNat + 16 :=
      u64_add_toNat_noWrap (by change data.toNat + 16 < _; omega)
    have addr := u64_add_toNat_noWrap (a := data) (b := off) (by omega)
    refine WritesWithin.weaken ?_ (WritesWithin.storeU64 _ _ _ (by omega))
    intro p hp
    refine .inl (inSpan_mono ?_ ?_ hp)
    · omega
    · change (data + off).toNat + 8 ≤ (data + yesOffset).toNat + 24
      omega
  unfold cast
  exact afterRead (PureM.loadU64 _ _) fun _ =>
    afterRead (PureM.require _ _) fun _ =>
    afterRead (PureM.requireKeyEq _ _ _) fun _ =>
    afterRead (PureM.require _ _) fun _ =>
    afterRead (PureM.loadU64 _ _) fun _ =>
    afterRead (PureM.loadU64 _ _) fun _ =>
    afterRead (PureM.loadU64 _ _) fun _ =>
    afterRead (PureM.checkedAdd64 _ _) fun yes =>
    afterRead (PureM.checkedAdd64 _ _) fun no =>
    afterRead (PureM.checkedAdd64 _ _) fun _ =>
    afterRead (PureM.require _ _) fun _ =>
    WritesWithin.bind status fun _ =>
    WritesWithin.bind (write yesOffset yes (by decide)) fun _ =>
    WritesWithin.bind (write noOffset no (by decide)) fun _ =>
    write verdictOffset _ (by decide)

-- In either branch the writable header range is between the version and
-- board key, and the job lies strictly before the snapshot. Any header word
-- beyond the writable range is also unchanged.
private theorem fixedInputs {data : Ptr} {j start len width : UInt64} {s t : SvmState}
    (bound : data.toNat + 5000 ≤ 2^64) (valid : j < 8)
    (safe : 8 ≤ start.toNat ∧ start.toNat + len.toNat ≤ 40 ∧ width.toNat ≤ 56)
    (outside : memEqOutside t.mem s.mem
      (fun p => inSpan (data + start) len p ∨ inSpan (jobPtr data j) width p)) :
    RecordFrame data s t ∧
      ∀ off : UInt64, start.toNat + len.toNat ≤ off.toNat → off.toNat + 8 ≤ 104 →
        t.readU64 (data + off) = s.readU64 (data + off) := by
  have slot := slotBounds bound valid
  have startAddr := u64_add_toNat_noWrap (a := data) (b := start) (by omega)
  have fixed {base size : UInt64}
      (apart : base.toNat + size.toNat ≤ data.toNat + 8 ∨
        (data.toNat + start.toNat + len.toNat ≤ base.toNat ∧
          base.toNat + size.toNat ≤ data.toNat + 104) ∨
        data.toNat + 552 ≤ base.toNat) : memEqRange t.mem s.mem base size := by
    exact memEqRange_of_memEqOutside outside (fun p hp => by unfold inSpan at hp ⊢; omega)
  have addr (off : UInt64) (small : off.toNat ≤ 552) :=
    u64_add_toNat_noWrap (a := data) (b := off) (by omega)
  have board : (data + boardOffset).toNat = data.toNat + 40 := addr _ (by decide)
  have proposal : (data + proposalOffset).toNat = data.toNat + 72 := addr _ (by decide)
  have snapshot : (data + snapshotOffset).toNat = data.toNat + 552 := addr _ (by decide)
  have n8 : (8 : UInt64).toNat = 8 := rfl
  have n32 : (32 : UInt64).toNat = 32 := rfl
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · exact readU64_eq_of_memEqRange (by omega) (fixed (by omega))
  · exact readPubkey_eq_of_memEqRange (by omega) (fixed (by omega))
  · exact readPubkey_eq_of_memEqRange (by omega) (fixed (by omega))
  · exact fixed (.inr (.inr (by omega)))
  · intro off lo hi
    have here := addr off (by omega)
    exact readU64_eq_of_memEqRange (by omega) (fixed (by omega))

theorem claimFrame {data owner : Ptr} {j x y : UInt64} {s t : SvmState}
    (bound : data.toNat + 5000 ≤ 2^64) (valid : j < 8)
    (run : claim data owner j x y s = .ok () t) :
    RecordFrame data s t ∧
    t.readU64 (data + yesOffset) = s.readU64 (data + yesOffset) ∧
    t.readU64 (data + noOffset) = s.readU64 (data + noOffset) ∧
    t.readU64 (data + verdictOffset) = s.readU64 (data + verdictOffset) := by
  obtain ⟨frame, unchanged⟩ := fixedInputs (s := s) (t := t) bound valid
    (by decide) (claimWrites bound valid s () t run)
  exact ⟨frame, unchanged _ (by decide) (by decide), unchanged _ (by decide) (by decide),
    unchanged _ (by decide) (by decide)⟩

theorem castFrame {data owner : Ptr} {j x y : UInt64} {s t : SvmState}
    (bound : data.toNat + 5000 ≤ 2^64) (valid : j < 8)
    (run : cast data owner j x y s = .ok () t) : RecordFrame data s t :=
  (fixedInputs (s := s) (t := t) bound valid (by decide) (castWrites bound valid s () t run)).1

end Foundra.AuraEarned
