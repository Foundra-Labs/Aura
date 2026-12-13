import Foundra.ConditionalAction

set_option warningAsError true

open LeanSVM

namespace Foundra.HeadToHead

abbrev recordSize : UInt64 := 256
abbrev offered : UInt64 := 1
abbrev accepted : UInt64 := 2
abbrev resolvedYes : UInt64 := 3
abbrev resolvedNo : UInt64 := 4
abbrev voided : UInt64 := 5
abbrev outsideWindow : UInt64 := 1

abbrev choiceOffset : UInt64 := 8
abbrev acceptByOffset : UInt64 := 16
abbrev cutoffOffset : UInt64 := 24
abbrev resolveByOffset : UInt64 := 32
abbrev decisionSlotOffset : UInt64 := 40
abbrev makerOffset : UInt64 := 48
abbrev takerOffset : UInt64 := 80
abbrev verifierOffset : UInt64 := 112
abbrev evidenceOffset : UInt64 := 144
abbrev termsOffset : UInt64 := 176
abbrev feeOffset : UInt64 := 208
abbrev oracleCreditOffset : UInt64 := 216
abbrev oracleOffset : UInt64 := 224

@[inline] def requireAcceptance (status evidenceStatus now acceptBy : UInt64) : SolanaM Unit :=
  if status ≠ offered ∨ evidenceStatus ≠ ConditionalAction.waiting then SolanaM.fail Err.invalidAccountData
  else if acceptBy ≤ now then SolanaM.fail outsideWindow
  else SolanaM.pure ()

@[inline] def requireSettlement (status now cutoff resolveBy : UInt64) : SolanaM Unit :=
  if status ≠ accepted then SolanaM.fail Err.invalidAccountData
  else if now < cutoff ∨ resolveBy ≤ now then SolanaM.fail outsideWindow
  else SolanaM.pure ()

@[inline] def resultFromReceipt (evidenceStatus decisionSlot cutoff : UInt64) : SolanaM UInt64 :=
  if evidenceStatus = ConditionalAction.delivered then
    if decisionSlot < cutoff then SolanaM.pure resolvedYes else SolanaM.fail Err.invalidAccountData
  else if evidenceStatus = ConditionalAction.waiting then SolanaM.pure resolvedNo
  else if (evidenceStatus = ConditionalAction.available ∨ evidenceStatus = ConditionalAction.claimed) ∧ cutoff ≤ decisionSlot then
    SolanaM.pure resolvedNo
  else SolanaM.fail Err.invalidAccountData

@[inline] def resultAndFee (evidenceStatus decisionSlot cutoff fee : UInt64) : SolanaM (UInt64 × UInt64) := do
  let outcome ← resultFromReceipt evidenceStatus decisionSlot cutoff
  return (outcome, fee)

theorem acceptanceClosesAtDeadline (now acceptBy : UInt64) (s : SvmState) (late : acceptBy ≤ now) :
    requireAcceptance offered ConditionalAction.waiting now acceptBy s = .err outsideWindow s := by
  simp [requireAcceptance, late, SolanaM.fail]

theorem settlementRequiresAcceptanceAndWindow (status now cutoff resolveBy : UInt64) (s next : SvmState)
    (h : requireSettlement status now cutoff resolveBy s = .ok () next) :
    status = accepted ∧ cutoff ≤ now ∧ now < resolveBy ∧ next = s := by
  by_cases inactive : status ≠ accepted
  · simp [requireSettlement, inactive, SolanaM.fail] at h
  by_cases outside : now < cutoff ∨ resolveBy ≤ now
  · simp [requireSettlement, inactive, outside, SolanaM.fail] at h
  simp [requireSettlement, inactive, outside, SolanaM.pure] at h
  exact ⟨Decidable.not_not.mp inactive, UInt64.not_lt.mp (fun hl => outside (Or.inl hl)),
    UInt64.not_le.mp (fun hl => outside (Or.inr hl)), h.symm⟩

theorem timelyAdmissionDeterminesYes (decisionSlot cutoff : UInt64) (s : SvmState) (timely : decisionSlot < cutoff) :
    resultFromReceipt ConditionalAction.delivered decisionSlot cutoff s = .ok resolvedYes s := by
  simp [resultFromReceipt, timely, SolanaM.pure]

theorem stillWaitingDeterminesNo (decisionSlot cutoff : UInt64) (s : SvmState) :
    resultFromReceipt ConditionalAction.waiting decisionSlot cutoff s = .ok resolvedNo s := by
  have different : ConditionalAction.waiting ≠ ConditionalAction.delivered := by decide
  simp [resultFromReceipt, different, SolanaM.pure]

theorem proofCreditsTheAgreedFee (evidenceStatus decisionSlot cutoff fee outcome credit : UInt64) (s next : SvmState)
    (h : resultAndFee evidenceStatus decisionSlot cutoff fee s = .ok (outcome, credit) next) : credit = fee := by
  cases evidence : resultFromReceipt evidenceStatus decisionSlot cutoff s <;>
    simp [resultAndFee, Bind.bind, SolanaM.bind, Pure.pure, SolanaM.pure, evidence] at h
  exact h.1.2.symm

@[inline] def openChallenge (record maker evidence : AccountView) (ix : ByteSlice) : SolanaM Unit := do
  SolanaM.require (ix.len == 144) Err.invalidInstructionData
  AccountView.requireSigner record
  AccountView.requireSigner maker
  let status ← AccountView.readDataU64 record 0
  SolanaM.require (status == 0) Err.accountAlreadyInitialized
  let choice ← loadU64 ix.ptr 8
  ForecastMarket.requireOutcome choice
  let acceptBy ← loadU64 ix.ptr 16
  let cutoff ← loadU64 ix.ptr 24
  let resolveBy ← loadU64 ix.ptr 32
  let fee ← loadU64 ix.ptr 40
  let now ← getClockSlot
  SolanaM.require (now < acceptBy && acceptBy < cutoff && cutoff < resolveBy) outsideWindow
  requireKeyNe (AccountView.keyPtr maker) (ix.ptr + 48) Err.invalidArgument
  requireKeyNe (AccountView.keyPtr record) (ix.ptr + 48) Err.invalidArgument
  requireKeyNe (AccountView.keyPtr evidence) (ix.ptr + 48) Err.invalidArgument
  ForecastMarket.requireOwnedAccount evidence (ix.ptr + 80) ConditionalAction.recordSize
  ForecastMarket.requireDigest (ix.ptr + 112)
  let evidenceStatus ← AccountView.readDataU64 evidence 0
  let evidenceCutoff ← AccountView.readDataU64 evidence ConditionalAction.cutoffOffset
  SolanaM.require (evidenceStatus == ConditionalAction.waiting && evidenceCutoff == cutoff) Err.invalidAccountData
  let data := AccountView.dataPtr record
  pubkeyCopy (data + makerOffset) (AccountView.keyPtr maker)
  pubkeyCopy (data + takerOffset) (ix.ptr + 48)
  pubkeyCopy (data + verifierOffset) (ix.ptr + 80)
  pubkeyCopy (data + evidenceOffset) (AccountView.keyPtr evidence)
  pubkeyCopy (data + termsOffset) (ix.ptr + 112)
  AccountView.writeDataU64 record choiceOffset choice
  AccountView.writeDataU64 record acceptByOffset acceptBy
  AccountView.writeDataU64 record cutoffOffset cutoff
  AccountView.writeDataU64 record resolveByOffset resolveBy
  AccountView.writeDataU64 record decisionSlotOffset 0
  AccountView.writeDataU64 record feeOffset fee
  AccountView.writeDataU64 record oracleCreditOffset 0
  AccountView.writeDataU64 record 0 offered

@[inline] def requireBoundEvidence (record evidence : AccountView) (cutoff : UInt64) : SolanaM Unit := do
  let data := AccountView.dataPtr record
  ForecastMarket.requireOwnedAccount evidence (data + verifierOffset) ConditionalAction.recordSize
  requireKeyEq (AccountView.keyPtr evidence) (data + evidenceOffset)
  let evidenceCutoff ← AccountView.readDataU64 evidence ConditionalAction.cutoffOffset
  SolanaM.require (evidenceCutoff == cutoff) Err.invalidAccountData

@[inline] def acceptChallenge (record taker evidence : AccountView) (ix : ByteSlice) : SolanaM Unit := do
  SolanaM.require (ix.len == 144) Err.invalidInstructionData
  AccountView.requireSigner taker
  let data := AccountView.dataPtr record
  requireKeyEq (AccountView.keyPtr taker) (data + takerOffset) Err.incorrectProgramId
  requireKeyEq (ix.ptr + 48) (data + makerOffset) Err.invalidInstructionData
  requireKeyEq (ix.ptr + 80) (data + verifierOffset) Err.invalidInstructionData
  requireKeyEq (ix.ptr + 112) (data + termsOffset) Err.invalidInstructionData
  let choice ← AccountView.readDataU64 record choiceOffset
  let acceptBy ← AccountView.readDataU64 record acceptByOffset
  let cutoff ← AccountView.readDataU64 record cutoffOffset
  let resolveBy ← AccountView.readDataU64 record resolveByOffset
  let fee ← AccountView.readDataU64 record feeOffset
  let expectedChoice ← loadU64 ix.ptr 8
  let expectedAcceptBy ← loadU64 ix.ptr 16
  let expectedCutoff ← loadU64 ix.ptr 24
  let expectedResolveBy ← loadU64 ix.ptr 32
  let expectedFee ← loadU64 ix.ptr 40
  SolanaM.require (choice == expectedChoice && acceptBy == expectedAcceptBy && cutoff == expectedCutoff &&
    resolveBy == expectedResolveBy && fee == expectedFee) Err.invalidInstructionData
  requireBoundEvidence record evidence cutoff
  let status ← AccountView.readDataU64 record 0
  let evidenceStatus ← AccountView.readDataU64 evidence 0
  let now ← getClockSlot
  requireAcceptance status evidenceStatus now acceptBy
  AccountView.writeDataU64 record 0 accepted

@[inline] def settleChallenge (record oracle evidence : AccountView) (ix : ByteSlice) : SolanaM Unit := do
  SolanaM.require (ix.len == 8) Err.invalidInstructionData
  AccountView.requireSigner oracle
  let data := AccountView.dataPtr record
  requireKeyNe (AccountView.keyPtr oracle) (data + makerOffset) Err.invalidArgument
  requireKeyNe (AccountView.keyPtr oracle) (data + takerOffset) Err.invalidArgument
  let status ← AccountView.readDataU64 record 0
  let cutoff ← AccountView.readDataU64 record cutoffOffset
  let resolveBy ← AccountView.readDataU64 record resolveByOffset
  let now ← getClockSlot
  requireSettlement status now cutoff resolveBy
  requireBoundEvidence record evidence cutoff
  let evidenceStatus ← AccountView.readDataU64 evidence 0
  let decisionSlot ← AccountView.readDataU64 evidence ConditionalAction.decisionSlotOffset
  let fee ← AccountView.readDataU64 record feeOffset
  let (outcome, credit) ← resultAndFee evidenceStatus decisionSlot cutoff fee
  pubkeyCopy (data + oracleOffset) (AccountView.keyPtr oracle)
  AccountView.writeDataU64 record oracleCreditOffset credit
  AccountView.writeDataU64 record decisionSlotOffset now
  AccountView.writeDataU64 record 0 outcome

@[inline] def voidChallenge (record : AccountView) : SolanaM Unit := do
  let status ← AccountView.readDataU64 record 0
  SolanaM.require (status == offered || status == accepted) Err.invalidAccountData
  let deadline ← AccountView.readDataU64 record (if status == offered then acceptByOffset else resolveByOffset)
  let now ← getClockSlot
  SolanaM.require (deadline <= now) outsideWindow
  AccountView.writeDataU64 record decisionSlotOffset now
  AccountView.writeDataU64 record 0 voided

def entrypoint (input : Ptr) : SolanaM Unit := do
  let count ← Input.numAccounts input
  if count == 1 then
    let (record, ix, program) ← Input.parse1 input
    ForecastMarket.requireOwnedAccount record program recordSize
    AccountView.requireWritable record
    SolanaM.require (ix.len == 8) Err.invalidInstructionData
    let op ← loadU64 ix.ptr 0
    SolanaM.require (op == 4) Err.invalidInstructionData
    voidChallenge record
  else
    SolanaM.require (count == 3) Err.invalidArgument
    let (record, party, evidence, ix, program) ← Input.parse3 input
    ForecastMarket.requireOwnedAccount record program recordSize
    AccountView.requireWritable record
    AccountView.requireNonDup party
    SolanaM.require (ix.len >= 8) Err.invalidInstructionData
    let op ← loadU64 ix.ptr 0
    if op == 1 then openChallenge record party evidence ix
    else if op == 2 then acceptChallenge record party evidence ix
    else if op == 3 then settleChallenge record party evidence ix
    else SolanaM.fail Err.invalidInstructionData

end Foundra.HeadToHead
