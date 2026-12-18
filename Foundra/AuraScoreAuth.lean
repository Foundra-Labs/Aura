import Foundra.AuraScoreMarket
import LeanSVM.Verify.Specs
import LeanSVM.Verify.Pure

/-! The V6 attestation path binds each score to a signed source account,
    its designated row and the market's exact terms commitment. The SVM
    supplies signer flags. No proof here infers real-world truth from them. -/
set_option warningAsError true
open LeanSVM LeanSVM.Verify
namespace Foundra.AuraScoreMarket.Auth

variable {s t : SvmState} {record source : AccountView} {program : Ptr}
    {ix : LeanSVM.ByteSlice}

private theorem ownedPure (record : AccountView) (program : Ptr) :
    PureM (PublicMarket.writableOwned record program recordSize) := by
  unfold PublicMarket.writableOwned ForecastMarket.requireOwnedAccount
  exact PureM.bind (PureM.bind (PureM.requireNonDup _ _) fun _ =>
    PureM.bind (PureM.requireKeyEq _ _ _) fun _ =>
    PureM.bind (PureM.dataLen _) fun _ => PureM.require _ _)
    fun _ => PureM.requireWritable _ _

private theorem livePure (record : AccountView) : PureM (requireLive record) := by
  unfold requireLive requireVersion PublicMarket.requireStatus
  exact PureM.bind (PureM.bind (PureM.readDataU64 _ _) fun _ => PureM.require _ _)
    fun _ => PureM.bind (PureM.readDataU64 _ _) fun _ => PureM.require _ _

/-- Everything checked before the clock syscall is measured on the original
    input state. The handler reads the window and both scores after the clock. -/
structure Authorized (s t : SvmState) (record source : AccountView)
    (ix : LeanSVM.ByteSlice) (program : Ptr) : Prop where
  owned : PublicMarket.writableOwned record program recordSize s = .ok () s
  live : requireLive record s = .ok () s
  distinct : s.mem source = ABI.nonDupMarker
  signed : s.readU8 (source + ABI.accIsSignerOffset) ≠ 0
  opcode : s.readU64 ix.ptr = 7
  index : s.readU64 (ix.ptr + 8) < 3
  identity : readPubkey s (AccountView.keyPtr source) =
    readPubkey s (AccountView.dataPtr record + sourcesOffset + s.readU64 (ix.ptr + 8) * 32)
  terms : readPubkey s (ix.ptr + 16) =
    readPubkey s (AccountView.dataPtr record + AuraProofMarket.termsOffset)
  write : ∃ u, getClockSlot s = .ok s.slot u ∧
    u.readU64 (AccountView.dataPtr record + DirectRange.cutoffOffset) ≤ s.slot ∧
    s.slot < u.readU64 (AccountView.dataPtr record + AuraChallengeMarket.resolveByOffset) ∧
    recordScore (AccountView.dataPtr record + scoresOffset + s.readU64 (ix.ptr + 8) * 24)
      (u.readU64 (ix.ptr + 48)) (u.readU64 (ix.ptr + 56)) u = .ok () t

private theorem pass {m : SolanaM Unit} {f : Unit → SolanaM Unit}
    (ok : (m >>= f) s = .ok () t) (read : PureM m) :
    m s = .ok () s ∧ f () s = .ok () t := by
  obtain ⟨v,u,h,tail⟩ := (bind_ok_iff ..).mp ok
  cases v
  have eq := read.eq_state h
  subst u
  exact ⟨h,tail⟩

private def writeRow (data ptr index : Ptr) : SolanaM Unit := do
  let now ← getClockSlot
  let cutoff ← loadU64 data DirectRange.cutoffOffset
  let deadline ← loadU64 data AuraChallengeMarket.resolveByOffset
  AuraProofMarket.requireReportWindow now cutoff deadline
  let a ← loadU64 ptr 48
  let b ← loadU64 ptr 56
  recordScore (data + scoresOffset + index * 24) a b

private def checkKeys (data ptr key op index : Ptr) : SolanaM Unit := do
  SolanaM.require (op == 7 && index < 3) Err.invalidInstructionData
  requireKeyEq key (data + sourcesOffset + index * 32) Err.invalidInstructionData
  requireKeyEq (ptr + 16) (data + AuraProofMarket.termsOffset) Err.invalidInstructionData
  writeRow data ptr index

private def checkInstruction (data ptr key : Ptr) : SolanaM Unit := do
  let op ← loadU64 ptr 0
  let index ← loadU64 ptr 8
  checkKeys data ptr key op index

private def checkSigner (record source : AccountView) (ptr : Ptr) : SolanaM Unit := do
  AccountView.requireNonDup source
  AccountView.requireSigner source
  checkInstruction (AccountView.dataPtr record) ptr (AccountView.keyPtr source)

private theorem attestEq :
    attest record source ix program = (do
      PublicMarket.writableOwned record program recordSize
      requireLive record
      checkSigner record source ix.ptr : SolanaM Unit) := by
  unfold attest checkSigner checkInstruction checkKeys writeRow
  rfl

private theorem finish (data ptr index : Ptr) (sp : s.stackSp = 0x200001000)
    (ok : writeRow data ptr index s = .ok () t) :
    ∃ u, getClockSlot s = .ok s.slot u ∧
    u.readU64 (data + DirectRange.cutoffOffset) ≤ s.slot ∧
    s.slot < u.readU64 (data + AuraChallengeMarket.resolveByOffset) ∧
    recordScore (data + scoresOffset + index * 24)
      (u.readU64 (ptr + 48)) (u.readU64 (ptr + 56)) u = .ok () t := by
  unfold writeRow at ok
  obtain ⟨u,clock,_,_⟩ := getClockSlot_succeeds s (by rw [sp]; decide) (by rw [sp]; decide)
  simp only [AuraProofMarket.requireReportWindow,loadU64,rawLoadU64,bind,SolanaM.bind,
    clock,SolanaM.require,Bool.and_eq_true,decide_eq_true_eq] at ok
  by_cases inTime : u.readU64 (data + DirectRange.cutoffOffset) ≤ s.slot ∧
      s.slot < u.readU64 (data + AuraChallengeMarket.resolveByOffset)
  · rw [ite_eq_left inTime] at ok
    exact ⟨u,clock,inTime.1,inTime.2,ok⟩
  · rw [ite_eq_right inTime] at ok
    contradiction

private theorem checkWindow {data ptr key op index : Ptr}
    (ok : checkKeys data ptr key op index s = .ok () t) :
    (op = 7 ∧ index < 3) ∧
      readPubkey s key = readPubkey s (data + sourcesOffset + index * 32) ∧
      readPubkey s (ptr + 16) = readPubkey s (data + AuraProofMarket.termsOffset) ∧
      writeRow data ptr index s = .ok () t := by
  unfold checkKeys at ok
  have guard := pass ok (PureM.require _ _)
  have valid := ((require_ok_iff ..).mp guard.1).1
  simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at valid
  have identity := pass guard.2 (PureM.requireKeyEq _ _ _)
  have terms := pass identity.2 (PureM.requireKeyEq _ _ _)
  exact ⟨valid,((requireKeyEq_ok_iff ..).mp identity.1).1,
    ((requireKeyEq_ok_iff ..).mp terms.1).1,terms.2⟩

private theorem signedStep {ptr : Ptr}
    (ok : checkSigner record source ptr s = .ok () t) :
    s.mem source = ABI.nonDupMarker ∧ s.readU8 (source + ABI.accIsSignerOffset) ≠ 0 ∧
    checkInstruction (AccountView.dataPtr record) ptr (AccountView.keyPtr source) s = .ok () t := by
  unfold checkSigner at ok
  have nd := pass ok (PureM.requireNonDup _ _)
  have sig := pass nd.2 (PureM.requireSigner _ _)
  exact ⟨((requireNonDup_ok_iff ..).mp nd.1).1,((requireSigner_ok_iff ..).mp sig.1).1,sig.2⟩

private theorem readOp (ptr : Ptr) (f : UInt64 → UInt64 → SolanaM Unit)
    (ok : (do
      let op ← loadU64 ptr 0
      let idx ← loadU64 ptr 8
      f op idx : SolanaM Unit) s = .ok () t) :
    f (s.readU64 ptr) (s.readU64 (ptr + 8)) s = .ok () t := by
  simpa only [bind,SolanaM.bind,loadU64,rawLoadU64,UInt64.add_zero] using ok

theorem attestAuthorized (sp : s.stackSp = 0x200001000)
    (ok : attest record source ix program s = .ok () t) :
    Authorized s t record source ix program := by
  rw [attestEq] at ok
  have owned := pass ok (ownedPure _ _)
  have live := pass owned.2 (livePure _)
  have sig := signedStep live.2
  have keys := checkWindow (readOp ix.ptr
    (checkKeys (AccountView.dataPtr record) ix.ptr (AccountView.keyPtr source)) sig.2.2)
  exact ⟨owned.1,live.1,sig.1,sig.2.1,keys.1.1,keys.1.2,keys.2.1,keys.2.2.1,
    finish _ _ _ sp keys.2.2.2⟩

variable {row a b : UInt64}

/-- A different ordered score pair invalidates a previously accepted row. -/
theorem conflictingScore (used : s.readU64 row = 1)
    (incompatible : s.readU64 (row + 8) ≠ a ∨ s.readU64 (row + 16) ≠ b) :
    recordScore row a b s = .ok () (s.writeU64 row 2) := by
  simp [recordScore,bind,SolanaM.bind,loadU64,rawLoadU64,storeU64,rawStoreU64,used,incompatible]

/-- Even resubmitting the original score cannot clear a conflict. -/
theorem stickyConflict (conflict : s.readU64 row = 2)
    (ok : recordScore row a b s = .ok () t) : t.readU64 row = 2 := by
  simp [recordScore,bind,SolanaM.bind,loadU64,rawLoadU64,storeU64,conflict] at ok
  split at ok
  · cases ok
    exact readU64_writeU64_same' ..
  · cases ok
    exact conflict

end Foundra.AuraScoreMarket.Auth
