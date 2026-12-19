import Foundra.AuraObserveWire
import Foundra.AuraObserveDelivery
import Foundra.AuraObserveDecision

/-! A concrete three-account V8 release. Copy the escrow from one
    source state and the canonical event from another. Build an empty
    system wallet for just the selected side. This constructs source ABI
    inputs, leaving bank serialization and admission separate. -/
set_option warningAsError true
open LeanSVM LeanSVM.Verify
namespace Foundra.AuraObserveMarket.Delivery
open Wire (releaseProgram releaseLength releaseCommand)
open AuraIndependentMarket (recipientOffset releasedOffset)

private def inside (x addr width : UInt64) : Bool :=
  decide (addr.toNat ≤ x.toNat ∧ x.toNat < addr.toNat + width.toNat)

private def inputByte (a b : SvmState) (side x : UInt64) : UInt8 :=
  if inside x (field 0) recordSize then a.mem x
  else if inside x (AccountView.keyPtr record) 72 then a.mem x
  else if inside x (AccountView.keyPtr event) 72 then b.mem x
  else if inside x (AccountView.dataPtr event) 672 then b.mem x
  else if inside x (AccountView.keyPtr wallet) 32 then
    (writePubkey SvmState.empty (AccountView.keyPtr wallet)
      (readPubkey a (AccountView.dataPtr record + recipientOffset side))).mem x
  else if inside x releaseProgram 32 then
    (writePubkey SvmState.empty releaseProgram (readPubkey a (AccountView.ownerPtr record))).mem x
  else if inside x input 8 then (SvmState.empty.writeU64 input 3).mem x
  else if inside x (record + ABI.accDataLenOffset) 8 then
    (SvmState.empty.writeU64 (record + ABI.accDataLenOffset) recordSize).mem x
  else if inside x (event + ABI.accDataLenOffset) 8 then
    (SvmState.empty.writeU64 (event + ABI.accDataLenOffset) 672).mem x
  else if inside x releaseLength 8 then (SvmState.empty.writeU64 releaseLength 16).mem x
  else if inside x releaseCommand 8 then (SvmState.empty.writeU64 releaseCommand 6).mem x
  else if inside x (releaseCommand + 8) 8 then (SvmState.empty.writeU64 (releaseCommand + 8) side).mem x
  else if x = record ∨ x = wallet ∨ x = event then ABI.nonDupMarker
  else if x = record + ABI.accIsWritableOffset ∨ x = wallet + ABI.accIsWritableOffset then 1
  else if inside x (wallet - 8) 8 || inside x (event - 8) 8 || inside x (releaseLength - 8) 8 then 255
  else 0

def repackInput (a b : SvmState) (side : UInt64) : SvmState :=
  { a with
    mem := inputByte a b side, stackSp := 0x200001000,
    logs := [], txDataAllocated := 0, returnData := [], returnDataProgramId := [],
    callerProgramId := (List.range 32).map fun i => a.mem (AccountView.ownerPtr record + i.toUInt64) }

variable (a b : SvmState) (side : UInt64)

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
    memEqRange (repackInput a b side).mem a.mem addr width := by
  intro x hx
  change inputByte a b side x = _
  unfold inSpan at hx
  unfold inputByte
  rcases subset with h | h
  · rw [ite_eq_left (within (by unfold inSpan; omega))]
  · rw [ite_eq_left (within (addr := AccountView.keyPtr record) (width := 72)
      (by unfold inSpan; omega))]
    split <;> rfl

theorem repackUnsigned :
    (repackInput a b side).readU8 (record + ABI.accIsSignerOffset) = 0 ∧
    (repackInput a b side).readU8 (wallet + ABI.accIsSignerOffset) = 0 ∧
    (repackInput a b side).readU8 (event + ABI.accIsSignerOffset) = 0 := by
  exact ⟨rfl,rfl,rfl⟩

theorem repackProgram :
    readPubkey (repackInput a b side) (AccountView.ownerPtr record) =
      readPubkey a (AccountView.ownerPtr record) ∧
    readPubkey (repackInput a b side) releaseProgram =
      readPubkey a (AccountView.ownerPtr record) := by
  constructor
  · exact readPubkey_eq_of_memEqRange (by decide) (unchanged a b side _ _ (by decide))
  · refine Eq.trans ?_ (readPubkey_writePubkey_same SvmState.empty releaseProgram _ (by decide))
    apply readPubkey_eq_of_memEqRange (by decide)
    intro x hx
    change inputByte a b side x = _
    simp (disch := unfold spansDisjoint; decide) only [inputByte, outside hx, within hx,
      Bool.false_eq_true, ↓reduceIte]

private theorem recipientProof :
    readPubkey (repackInput a b side) (AccountView.keyPtr wallet) =
    readPubkey (repackInput a b side) (AccountView.dataPtr record + recipientOffset side) := by
  have same : readPubkey (repackInput a b side) (AccountView.dataPtr record + recipientOffset side) =
      readPubkey a (AccountView.dataPtr record + recipientOffset side) := by
    unfold recipientOffset
    split <;> exact readPubkey_eq_of_memEqRange (by decide) (unchanged a b side _ _ (by decide))
  rw [same]
  refine Eq.trans ?_ (readPubkey_writePubkey_same SvmState.empty (AccountView.keyPtr wallet) _ (by decide))
  apply readPubkey_eq_of_memEqRange (by decide)
  intro x hx
  change inputByte a b side x = _
  simp (disch := unfold spansDisjoint; decide) only [inputByte, outside hx, within hx,
    Bool.false_eq_true, ↓reduceIte]

private theorem wireProof : Wire.Release (repackInput a b side) side := by
  refine ⟨?_,rfl,?_,rfl,?_,rfl,?_,?_,?_,?_⟩
  · refine Eq.trans ?_ (readU64_writeU64_same' SvmState.empty input 3)
    apply readU64_eq_of_memEqRange (by decide)
    intro x hx
    change inputByte a b side x = _
    simp (disch := unfold spansDisjoint; decide) only [inputByte, outside hx, within hx,
      Bool.false_eq_true, ↓reduceIte]
  · refine Eq.trans ?_ (readU64_writeU64_same' SvmState.empty (record + ABI.accDataLenOffset) recordSize)
    apply readU64_eq_of_memEqRange (by decide)
    intro x hx
    change inputByte a b side x = _
    simp (disch := unfold spansDisjoint; decide) only [inputByte, outside hx, within hx,
      Bool.false_eq_true, ↓reduceIte]
  · change SvmState.empty.readU64 (wallet + ABI.accDataLenOffset) = 0
    decide
  · refine Eq.trans ?_ (readU64_writeU64_same' SvmState.empty (event + ABI.accDataLenOffset) 672)
    apply readU64_eq_of_memEqRange (by decide)
    intro x hx
    change inSpan (event + ABI.accDataLenOffset) 8 x at hx
    change inputByte a b side x = _
    simp (disch := unfold spansDisjoint; decide) only [inputByte, outside hx, within hx,
      Bool.false_eq_true, ↓reduceIte]
  · refine Eq.trans ?_ (readU64_writeU64_same' SvmState.empty releaseLength 16)
    apply readU64_eq_of_memEqRange (by decide)
    intro x hx
    change inputByte a b side x = _
    simp (disch := unfold spansDisjoint; decide) only [inputByte, outside hx, within hx,
      Bool.false_eq_true, ↓reduceIte]
  · refine Eq.trans ?_ (readU64_writeU64_same' SvmState.empty releaseCommand 6)
    apply readU64_eq_of_memEqRange (by decide)
    intro x hx
    change inputByte a b side x = _
    simp (disch := unfold spansDisjoint; decide) only [inputByte, outside hx, within hx,
      Bool.false_eq_true, ↓reduceIte]
  · refine Eq.trans ?_ (readU64_writeU64_same' SvmState.empty (releaseCommand + 8) side)
    apply readU64_eq_of_memEqRange (by decide)
    intro x hx
    change inputByte a b side x = _
    simp (disch := unfold spansDisjoint; decide) only [inputByte, outside hx, within hx,
      Bool.false_eq_true, ↓reduceIte]

private theorem preserved (off : UInt64) (bound : off ≤ 1176) :
    (repackInput a b side).readU64 (field off) = a.readU64 (field off) := by
  have h : off.toNat ≤ 1176 := UInt64.le_iff_toNat_le.mp bound
  have ptr : (field off).toNat = 17179869280 + off.toNat := by
    unfold field
    rw [UInt64.toNat_add,UInt64.toNat_add ABI.accDataOffset off]
    have addr : record.toNat = 17179869192 := rfl
    have data : ABI.accDataOffset.toNat = 88 := rfl
    omega
  apply readU64_eq_of_memEqRange (by omega)
  apply unchanged
  left
  change 17179869280 ≤ (field off).toNat ∧ (field off).toNat + 8 ≤ 17179869280 + 1184
  omega

private theorem preservedEventHeader :
    memEqRange (repackInput a b side).mem b.mem (AccountView.keyPtr event) 72 := by
  intro x hx
  change inputByte a b side x = _
  simp (disch := unfold spansDisjoint; decide) only [inputByte, outside hx, within hx,
    Bool.false_eq_true, ↓reduceIte]

private theorem preservedEventData :
    memEqRange (repackInput a b side).mem b.mem (AccountView.dataPtr event) 672 := by
  intro x hx
  change inputByte a b side x = _
  simp (disch := unfold spansDisjoint; decide) only [inputByte, outside hx, within hx,
    Bool.false_eq_true, ↓reduceIte]

/-- Input validity that does not require any particular state of the
    accounts. Matching of the event to the wager is proved separately. -/
structure Packed (a b c : SvmState) (side : UInt64) : Prop where
  wire : Wire.Release c side
  owned : PublicMarket.writableOwned record releaseProgram recordSize c = .ok () c
  writable : c.readU8 (wallet + ABI.accIsWritableOffset) ≠ 0
  recipient : readPubkey c (AccountView.keyPtr wallet) =
    readPubkey c (AccountView.dataPtr record + recipientOffset side)
  empty : c.readU64 (balance wallet) = 0
  unsigned : c.readU8 (record + ABI.accIsSignerOffset) = 0 ∧
    c.readU8 (wallet + ABI.accIsSignerOffset) = 0 ∧ c.readU8 (event + ABI.accIsSignerOffset) = 0
  sameKey : readPubkey c (AccountView.keyPtr record) = readPubkey a (AccountView.keyPtr record)
  sameOwner : readPubkey c (AccountView.ownerPtr record) = readPubkey a (AccountView.ownerPtr record)
  program : readPubkey c releaseProgram = readPubkey a (AccountView.ownerPtr record)
  sameBalance : c.readU64 (balance record) = a.readU64 (balance record)
  sameData : ∀ off : UInt64, off ≤ 1176 → c.readU64 (field off) = a.readU64 (field off)
  header : memEqRange c.mem a.mem (AccountView.keyPtr record) 64
  recordBytes : memEqRange c.mem a.mem (AccountView.dataPtr record) recordSize
  eventHeader : memEqRange c.mem b.mem (AccountView.keyPtr event) 72
  eventBytes : memEqRange c.mem b.mem (AccountView.dataPtr event) 672

theorem repack : Packed a b (repackInput a b side) side := by
  obtain ⟨same,program⟩ := repackProgram a b side
  refine ⟨wireProof a b side,?_,?_,recipientProof a b side,?_,repackUnsigned a b side,
    readPubkey_eq_of_memEqRange (by decide) (unchanged a b side _ _ (by decide)),same,program,
    readU64_eq_of_memEqRange (by decide) (unchanged a b side _ _ (by decide)),
    preserved a b side,unchanged a b side _ _ (by decide),unchanged a b side _ _ (by decide),
    preservedEventHeader a b side,preservedEventData a b side⟩
  · let c := repackInput a b side
    have nd : AccountView.requireNonDup record Err.invalidAccountData c = .ok () c :=
      (requireNonDup_ok_iff ..).mpr ⟨rfl,rfl⟩
    have own : requireKeyEq (AccountView.ownerPtr record) releaseProgram Err.illegalOwner c = .ok () c :=
      (requireKeyEq_ok_iff ..).mpr ⟨same.trans program.symm,rfl⟩
    have size : AccountView.dataLen record c = .ok recordSize c := by
      exact (rawLoadU64_ok_iff ..).mpr ⟨(wireProof a b side).size.symm,rfl⟩
    have wr : AccountView.requireWritable record Err.invalidAccountData c = .ok () c := by
      apply (requireWritable_ok_iff ..).mpr
      refine ⟨?_,rfl⟩
      change (1 : UInt8) ≠ 0
      decide
    change PublicMarket.writableOwned record releaseProgram recordSize c = .ok () c
    simp only [PublicMarket.writableOwned, ForecastMarket.requireOwnedAccount, bind, SolanaM.bind,
      nd,own,size,SolanaM.require,beq_self_eq_true,↓reduceIte,SolanaM.pure,wr]
  · change (1 : UInt8) ≠ 0
    decide
  · change SvmState.empty.readU64 (balance wallet) = 0
    decide

end Foundra.AuraObserveMarket.Delivery

namespace Foundra.AuraObserveMarket.Delivery
open Wire (finalProgram releaseProgram)

/-- Cross-state conditions independent of the selected payee. The event
    view supplies the same authorized key, roster, terms and deadlines. -/
def Pinned (a b : SvmState) : Prop :=
  readPubkey b (AccountView.ownerPtr event) = readPubkey a (AccountView.ownerPtr record) ∧
  readPubkey b (AccountView.keyPtr event) = readPubkey a (AccountView.dataPtr record + eventOffset) ∧
  readPubkey b (AccountView.dataPtr event + 48) = readPubkey a (AccountView.dataPtr record + rosterOffset) ∧
  readPubkey b (AccountView.dataPtr event + 16) =
    readPubkey a (AccountView.dataPtr record + AuraProofMarket.termsOffset) ∧
  word b event 0 = schemaVersion ∧
  Window b event (word a record DirectRange.cutoffOffset)
    (word a record AuraChallengeMarket.resolveByOffset) ∧ Certified b event

variable {a b c s : SvmState} {side : UInt64}

private theorem eventWord (p : Packed a b c side) (off : UInt64)
    (lo : (AccountView.dataPtr event).toNat ≤ (event + (ABI.accDataOffset + off)).toNat)
    (hi : (event + (ABI.accDataOffset + off)).toNat + (8 : UInt64).toNat ≤
      (AccountView.dataPtr event).toNat + (672 : UInt64).toNat)
    (wrap : (event + (ABI.accDataOffset + off)).toNat + 8 ≤ 2^64) :
    word c event off = word b event off :=
  readU64_eq_of_memEqRange wrap (memEqRange_sub p.eventBytes lo hi)

theorem Packed.rulingEq (p : Packed a b c side) : ruling c event = ruling b event := by
  simp (disch := decide) only [ruling,rows,eventWord p]

theorem Packed.bound (p : Packed a b c side) (pin : Pinned a b) :
    Bound c record event releaseProgram := by
  rcases pin with ⟨owner,key,auth,terms,version,window,time⟩
  refine ⟨⟨p.wire.source,?_,p.wire.eventSize,?_,?_,?_,?_⟩,?_,?_⟩
  · rw [p.program, ←owner]
    exact readPubkey_eq_of_memEqRange (by decide) (memEqRange_sub p.eventHeader (by decide) (by decide))
  · refine Eq.trans ?_ (Eq.trans key (Eq.symm ?_))
    · exact readPubkey_eq_of_memEqRange (by decide) (memEqRange_sub p.eventHeader (by decide) (by decide))
    · exact readPubkey_eq_of_memEqRange (by decide) (memEqRange_sub p.recordBytes (by decide) (by decide))
  · refine Eq.trans ?_ (Eq.trans auth (Eq.symm ?_))
    · exact readPubkey_eq_of_memEqRange (by decide) (memEqRange_sub p.eventBytes (by decide) (by decide))
    · exact readPubkey_eq_of_memEqRange (by decide) (memEqRange_sub p.recordBytes (by decide) (by decide))
  · refine Eq.trans ?_ (Eq.trans terms (Eq.symm ?_))
    · exact readPubkey_eq_of_memEqRange (by decide) (memEqRange_sub p.eventBytes (by decide) (by decide))
    · exact readPubkey_eq_of_memEqRange (by decide) (memEqRange_sub p.recordBytes (by decide) (by decide))
  · exact (eventWord p _ (by decide) (by decide) (by decide)).trans version
  · change Window c event (c.readU64 (field DirectRange.cutoffOffset))
      (c.readU64 (field AuraChallengeMarket.resolveByOffset))
    simp (disch := decide) only [Window,eventWord p,p.sameData]
    exact window
  · simp (disch := decide) only [Certified,ruling,rows,eventWord p]
    exact time

/-- A view translated by one empty account stride. Only the event bytes
    from this view are selected in the destination input. -/
def moveEvent (s : SvmState) : SvmState :=
  { s with mem := fun x => s.mem (x - ABI.accFixedStride) }

theorem moveRuling (s : SvmState) : ruling (moveEvent s) event = ruling s wallet := by
  rfl

theorem pinFinal (bound : Bound s record wallet finalProgram)
    (owner : readPubkey s (AccountView.ownerPtr record) = readPubkey s finalProgram) :
    Pinned s (moveEvent s) := by
  rcases bound with ⟨⟨_,prog,_,key,auth,terms,version⟩,window,time⟩
  exact ⟨prog.trans owner.symm,key,auth,terms,version,window,time⟩

end Foundra.AuraObserveMarket.Delivery
