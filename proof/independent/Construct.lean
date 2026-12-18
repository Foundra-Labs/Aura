import Sequence

/-! A concrete input witness for each release. The source machine sees a
    writable nonsigning escrow followed by one writable nonsigning empty
    system wallet. The record owner supplies the program identifier, and
    the original selected address supplies the second key. This constructs
    the source ABI. Admission, external signatures and bank serialization
    are separate from the source-level statement. -/
set_option warningAsError true
open LeanSVM LeanSVM.Verify
namespace Foundra.AuraIndependentMarket.Payment

private def inside (x addr width : UInt64) : Bool :=
  decide (addr.toNat ≤ x.toNat ∧ x.toNat < addr.toNat + width.toNat)

private def inputByte (a : SvmState) (side x : UInt64) : UInt8 :=
  if inside x (field 0) recordSize then a.mem x
  else if inside x (AccountView.keyPtr record) 72 then a.mem x
  else if inside x (AccountView.keyPtr wallet) 32 then
    (writePubkey SvmState.empty (AccountView.keyPtr wallet)
      (readPubkey a (AccountView.dataPtr record + recipientOffset side))).mem x
  else if inside x programAddr 32 then
    (writePubkey SvmState.empty programAddr (readPubkey a (AccountView.ownerPtr record))).mem x
  else if inside x Seal.input 8 then (SvmState.empty.writeU64 Seal.input 2).mem x
  else if inside x (record + ABI.accDataLenOffset) 8 then
    (SvmState.empty.writeU64 (record + ABI.accDataLenOffset) recordSize).mem x
  else if inside x lengthAddr 8 then (SvmState.empty.writeU64 lengthAddr 16).mem x
  else if inside x commandAddr 8 then (SvmState.empty.writeU64 commandAddr 6).mem x
  else if inside x (commandAddr + 8) 8 then (SvmState.empty.writeU64 (commandAddr + 8) side).mem x
  else if x = record ∨ x = wallet then ABI.nonDupMarker
  else if x = record + ABI.accIsWritableOffset ∨ x = wallet + ABI.accIsWritableOffset then 1
  else if inside x (wallet - 8) 8 || inside x (lengthAddr - 8) 8 then 255
  else 0

def repackInput (a : SvmState) (side : UInt64) : SvmState :=
  { a with
    mem := inputByte a side, stackSp := 0x200001000,
    logs := [], txDataAllocated := 0, returnData := [], returnDataProgramId := [],
    callerProgramId := (List.range 32).map fun i => a.mem (AccountView.ownerPtr record + i.toUInt64) }

variable (a : SvmState) (side : UInt64)

private theorem within {x addr width : UInt64} (hx : inSpan addr width x) :
    inside x addr width = true := decide_eq_true hx

private theorem outside {x addr width : UInt64} (hx : inSpan addr width x)
    {p n : UInt64} (hd : spansDisjoint p n addr width) :
    inside x p n = false := decide_eq_false (not_inSpan_of_spansDisjoint hd hx)

private theorem unchanged (addr width : UInt64)
    (subset : (field 0).toNat ≤ addr.toNat ∧ addr.toNat + width.toNat ≤
        (field 0).toNat + recordSize.toNat ∨
      (AccountView.keyPtr record).toNat ≤ addr.toNat ∧ addr.toNat + width.toNat ≤
        (AccountView.keyPtr record).toNat + (72:UInt64).toNat) :
    memEqRange (repackInput a side).mem a.mem addr width := by
  intro x hx
  change inputByte a side x = _
  unfold inSpan at hx
  unfold inputByte
  rcases subset with h | h
  · rw [ite_eq_left (within (by unfold inSpan; omega))]
  · rw [ite_eq_left (within (addr := AccountView.keyPtr record) (width := 72)
      (by unfold inSpan; omega))]
    split <;> rfl

theorem repackUnsigned :
    (repackInput a side).readU8 (record + ABI.accIsSignerOffset) = 0 ∧
    (repackInput a side).readU8 (wallet + ABI.accIsSignerOffset) = 0 := by
  exact ⟨rfl,rfl⟩

theorem repackProgram :
    readPubkey (repackInput a side) (AccountView.ownerPtr record) =
      readPubkey a (AccountView.ownerPtr record) ∧
    readPubkey (repackInput a side) programAddr =
      readPubkey a (AccountView.ownerPtr record) := by
  constructor
  · exact readPubkey_eq_of_memEqRange (by decide) (unchanged a side _ _ (by decide))
  · refine Eq.trans ?_ (readPubkey_writePubkey_same SvmState.empty programAddr _ (by decide))
    apply readPubkey_eq_of_memEqRange (by decide)
    intro x hx
    change inputByte a side x = _
    simp (disch := unfold spansDisjoint; decide) only [inputByte, outside hx, within hx,
      Bool.false_eq_true, ↓reduceIte]

private theorem recipientProof :
    readPubkey (repackInput a side) (AccountView.keyPtr wallet) =
    readPubkey (repackInput a side) (AccountView.dataPtr record + recipientOffset side) := by
  have same : readPubkey (repackInput a side) (AccountView.dataPtr record + recipientOffset side) =
      readPubkey a (AccountView.dataPtr record + recipientOffset side) := by
    unfold recipientOffset
    split <;> exact readPubkey_eq_of_memEqRange (by decide) (unchanged a side _ _ (by decide))
  rw [same]
  refine Eq.trans ?_ (readPubkey_writePubkey_same SvmState.empty (AccountView.keyPtr wallet) _ (by decide))
  apply readPubkey_eq_of_memEqRange (by decide)
  intro x hx
  change inputByte a side x = _
  simp (disch := unfold spansDisjoint; decide) only [inputByte, outside hx, within hx,
    Bool.false_eq_true, ↓reduceIte]

private theorem wireProof : Wire (repackInput a side) side := by
  refine ⟨?_,rfl,?_,rfl,?_,?_,?_,?_⟩
  · refine Eq.trans ?_ (readU64_writeU64_same' SvmState.empty Seal.input 2)
    apply readU64_eq_of_memEqRange (by decide)
    intro x hx
    change inputByte a side x = _
    simp (disch := unfold spansDisjoint; decide) only [inputByte, outside hx, within hx,
      Bool.false_eq_true, ↓reduceIte]
  · refine Eq.trans ?_ (readU64_writeU64_same' SvmState.empty (record + ABI.accDataLenOffset) recordSize)
    apply readU64_eq_of_memEqRange (by decide)
    intro x hx
    change inputByte a side x = _
    simp (disch := unfold spansDisjoint; decide) only [inputByte, outside hx, within hx,
      Bool.false_eq_true, ↓reduceIte]
  · change SvmState.empty.readU64 (wallet + ABI.accDataLenOffset) = 0
    decide
  · refine Eq.trans ?_ (readU64_writeU64_same' SvmState.empty lengthAddr 16)
    apply readU64_eq_of_memEqRange (by decide)
    intro x hx
    change inputByte a side x = _
    simp (disch := unfold spansDisjoint; decide) only [inputByte, outside hx, within hx,
      Bool.false_eq_true, ↓reduceIte]
  · refine Eq.trans ?_ (readU64_writeU64_same' SvmState.empty commandAddr 6)
    apply readU64_eq_of_memEqRange (by decide)
    intro x hx
    change inputByte a side x = _
    simp (disch := unfold spansDisjoint; decide) only [inputByte, outside hx, within hx,
      Bool.false_eq_true, ↓reduceIte]
  · refine Eq.trans ?_ (readU64_writeU64_same' SvmState.empty (commandAddr + 8) side)
    apply readU64_eq_of_memEqRange (by decide)
    intro x hx
    change inputByte a side x = _
    simp (disch := unfold spansDisjoint; decide) only [inputByte, outside hx, within hx,
      Bool.false_eq_true, ↓reduceIte]

private theorem preserved (off : UInt64) (bound : off ≤ 944) :
    (repackInput a side).readU64 (field off) = a.readU64 (field off) := by
  have h : off.toNat ≤ 944 := UInt64.le_iff_toNat_le.mp bound
  have ptr : (field off).toNat = 17179869280 + off.toNat := by
    unfold field
    rw [UInt64.toNat_add,UInt64.toNat_add]
    have addr : record.toNat = 17179869192 := rfl
    have data : ABI.accDataOffset.toNat = 88 := rfl
    omega
  apply readU64_eq_of_memEqRange (by omega)
  apply unchanged
  left
  change 17179869280 ≤ (field off).toNat ∧ (field off).toNat + 8 ≤ 17179869280 + 952
  omega

theorem repack : Repack a (repackInput a side) side := by
  refine ⟨readPubkey_eq_of_memEqRange (by decide) (unchanged a side _ _ (by decide)),
    readU64_eq_of_memEqRange (by decide) (unchanged a side _ _ (by decide)),
    preserved a side,wireProof a side,?_,?_,recipientProof a side,?_⟩
  · let b := repackInput a side
    have nd : AccountView.requireNonDup record Err.invalidAccountData b = .ok () b :=
      (requireNonDup_ok_iff ..).mpr ⟨rfl,rfl⟩
    have own : requireKeyEq (AccountView.ownerPtr record) programAddr Err.illegalOwner b = .ok () b :=
      (requireKeyEq_ok_iff ..).mpr ⟨(repackProgram a side).1.trans (repackProgram a side).2.symm,rfl⟩
    have size : AccountView.dataLen record b = .ok recordSize b := by
      exact (rawLoadU64_ok_iff ..).mpr ⟨(wireProof a side).size.symm,rfl⟩
    have wr : AccountView.requireWritable record Err.invalidAccountData b = .ok () b := by
      apply (requireWritable_ok_iff ..).mpr
      refine ⟨?_,rfl⟩
      change (1 : UInt8) ≠ 0
      decide
    change PublicMarket.writableOwned record programAddr recordSize b = .ok () b
    simp only [PublicMarket.writableOwned, ForecastMarket.requireOwnedAccount, bind, SolanaM.bind,
      nd,own,size,SolanaM.require,beq_self_eq_true,↓reduceIte,SolanaM.pure,wr]
  · change (1 : UInt8) ≠ 0
    decide
  · change SvmState.empty.readU64 (balance wallet) = 0
    decide

/-- The two input quantifiers in bothOrders have concrete witnesses.
    In particular this result has no existential premise on a next buffer. -/
theorem constructiveRefund {s : SvmState} {rent : Svm.RentSysvar} {first : UInt64}
    (h : Opening s rent) (valid : first < 2) :
    ∃ t c e, entrypoint Seal.input s = .ok () t ∧
      Seal.Sealed s t AuraChallengeMarket.refundedDispute ∧
      entrypoint Seal.input (repackInput t first) = .ok () c ∧
      RentOK rent (repackInput t first) c ∧
      (c.readU64 (balance wallet)).toNat = claim s first ∧
      entrypoint Seal.input (repackInput c (1-first)) = .ok () e ∧
      RentOK rent (repackInput c (1-first)) e ∧
      (e.readU64 (balance wallet)).toNat = claim s (1-first) ∧
      e.readU64 (field (releasedOffset first)) = 1 ∧
      e.readU64 (field (releasedOffset (1-first))) = 1 ∧
      e.readU64 (field 0) = AuraChallengeMarket.refundedDispute ∧
      Svm.rentExemptMinimum rent recordSize.toNat ≤ (e.readU64 (balance record)).toNat ∧
      (e.readU64 (balance record)).toNat + claim s first + claim s (1-first) =
        (s.readU64 (balance record)).toNat := by
  obtain ⟨t,ok,done,one⟩ := bothOrders h valid
  obtain ⟨c,ok1,rent1,paid1,two⟩ := one _ (repack t first)
  obtain ⟨e,rest⟩ := two _ (repack c (1-first))
  exact ⟨t,c,e,ok,done,ok1,rent1,paid1,rest⟩

end Foundra.AuraIndependentMarket.Payment
