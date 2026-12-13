import Foundra.HeadToHead

set_option warningAsError true

open LeanSVM

namespace Foundra.OraclePool

abbrev maxParticipants : UInt64 := 8
abbrev joinByOffset : UInt64 := 8
abbrev cutoffOffset : UInt64 := 16
abbrev resolveByOffset : UInt64 := 24
abbrev decisionSlotOffset : UInt64 := 32
abbrev feeOffset : UInt64 := 40
abbrev creditOffset : UInt64 := 48
abbrev capacityOffset : UInt64 := 56
abbrev yesCountOffset : UInt64 := 64
abbrev noCountOffset : UInt64 := 72
abbrev verifierOffset : UInt64 := 80
abbrev evidenceOffset : UInt64 := 112
abbrev termsOffset : UInt64 := 144
abbrev oracleOffset : UInt64 := 176
abbrev seatsOffset : UInt64 := 208
abbrev seatSize : UInt64 := 40
abbrev recordSize : UInt64 := seatsOffset + maxParticipants * seatSize

@[inline] def requireCapacity (yesCount noCount capacity : UInt64) : SolanaM Unit :=
  if 2 ≤ capacity ∧ capacity ≤ maxParticipants ∧ yesCount < capacity ∧ noCount < capacity ∧
      yesCount + noCount < capacity then SolanaM.pure ()
  else SolanaM.fail Err.invalidAccountData

theorem fullPoolRejectsEntry (yesCount noCount capacity : UInt64) (s : SvmState)
    (full : capacity ≤ yesCount + noCount) :
    requireCapacity yesCount noCount capacity s = .err Err.invalidAccountData s := by
  simp [requireCapacity, UInt64.not_lt.mpr full, SolanaM.fail]

@[inline] def seatOffset (index : UInt64) : UInt64 :=
  seatsOffset + index * seatSize

-- All slots are scanned, including the zeroed slots, with a fixed upper bound.
@[inline] def requireOutsideWallets (data wallet : Ptr) : Nat → SolanaM Unit
  | 0 => SolanaM.pure ()
  | count + 1 => do
    requireKeyNe wallet (data + seatOffset (UInt64.ofNat count)) Err.invalidArgument
    requireOutsideWallets data wallet count

@[inline] def writeSeat (pool : AccountView) (wallet : Ptr) (index choice : UInt64) : SolanaM Unit := do
  let offset := seatOffset index
  pubkeyCopy (AccountView.dataPtr pool + offset) wallet
  AccountView.writeDataU64 pool (offset + 32) choice
  let countOffset := if choice == ForecastMarket.yes then yesCountOffset else noCountOffset
  let count ← AccountView.readDataU64 pool countOffset
  AccountView.writeDataU64 pool countOffset (count + 1)

@[inline] def requireEvidence (evidence : AccountView) (verifier : Ptr) (cutoff : UInt64) :
    SolanaM Unit := do
  ForecastMarket.requireOwnedAccount evidence verifier ConditionalAction.recordSize
  let deadline ← AccountView.readDataU64 evidence ConditionalAction.cutoffOffset
  SolanaM.require (deadline == cutoff) Err.invalidAccountData

@[inline] def openPool (pool maker evidence : AccountView) (ix : ByteSlice) (choice : UInt64) :
    SolanaM Unit := do
  AccountView.requireSigner pool
  let status ← AccountView.readDataU64 pool 0
  SolanaM.require (status == 0) Err.accountAlreadyInitialized
  let joinBy ← loadU64 ix.ptr 16
  let cutoff ← loadU64 ix.ptr 24
  let resolveBy ← loadU64 ix.ptr 32
  let fee ← loadU64 ix.ptr 40
  let capacity ← loadU64 ix.ptr 48
  requireCapacity 0 0 capacity
  let now ← getClockSlot
  SolanaM.require (now < joinBy && joinBy < cutoff && cutoff < resolveBy) HeadToHead.outsideWindow
  requireEvidence evidence (ix.ptr + 56) cutoff
  let evidenceStatus ← AccountView.readDataU64 evidence 0
  SolanaM.require (evidenceStatus == ConditionalAction.waiting) Err.invalidAccountData
  ForecastMarket.requireDigest (ix.ptr + 88)
  let data := AccountView.dataPtr pool
  pubkeyCopy (data + verifierOffset) (ix.ptr + 56)
  pubkeyCopy (data + evidenceOffset) (AccountView.keyPtr evidence)
  pubkeyCopy (data + termsOffset) (ix.ptr + 88)
  AccountView.writeDataU64 pool joinByOffset joinBy
  AccountView.writeDataU64 pool cutoffOffset cutoff
  AccountView.writeDataU64 pool resolveByOffset resolveBy
  AccountView.writeDataU64 pool feeOffset fee
  AccountView.writeDataU64 pool capacityOffset capacity
  writeSeat pool (AccountView.keyPtr maker) 0 choice
  AccountView.writeDataU64 pool 0 HeadToHead.offered

@[inline] def requireBoundEvidence (pool evidence : AccountView) (cutoff : UInt64) : SolanaM Unit := do
  let data := AccountView.dataPtr pool
  requireKeyEq (AccountView.keyPtr evidence) (data + evidenceOffset) Err.invalidAccountData
  requireEvidence evidence (data + verifierOffset) cutoff

@[inline] def joinPool (pool entrant evidence : AccountView) (ix : ByteSlice) (choice : UInt64) :
    SolanaM Unit := do
  let data := AccountView.dataPtr pool
  let joinBy ← AccountView.readDataU64 pool joinByOffset
  let cutoff ← AccountView.readDataU64 pool cutoffOffset
  let resolveBy ← AccountView.readDataU64 pool resolveByOffset
  let fee ← AccountView.readDataU64 pool feeOffset
  let capacity ← AccountView.readDataU64 pool capacityOffset
  let expectedJoinBy ← loadU64 ix.ptr 16
  let expectedCutoff ← loadU64 ix.ptr 24
  let expectedResolveBy ← loadU64 ix.ptr 32
  let expectedFee ← loadU64 ix.ptr 40
  let expectedCapacity ← loadU64 ix.ptr 48
  requireKeyEq (ix.ptr + 56) (data + verifierOffset) Err.invalidInstructionData
  requireKeyEq (ix.ptr + 88) (data + termsOffset) Err.invalidInstructionData
  SolanaM.require (joinBy == expectedJoinBy && cutoff == expectedCutoff && resolveBy == expectedResolveBy &&
    fee == expectedFee && capacity == expectedCapacity) Err.invalidInstructionData
  requireBoundEvidence pool evidence cutoff
  let status ← AccountView.readDataU64 pool 0
  let evidenceStatus ← AccountView.readDataU64 evidence 0
  let now ← getClockSlot
  HeadToHead.requireAcceptance status evidenceStatus now joinBy
  let yesCount ← AccountView.readDataU64 pool yesCountOffset
  let noCount ← AccountView.readDataU64 pool noCountOffset
  requireCapacity yesCount noCount capacity
  let participants := yesCount + noCount
  if participants + 1 == capacity then
    SolanaM.require ((yesCount > 0 || choice == ForecastMarket.yes) &&
      (noCount > 0 || choice == ForecastMarket.no)) Err.invalidArgument
  requireOutsideWallets data (AccountView.keyPtr entrant) maxParticipants.toNat
  writeSeat pool (AccountView.keyPtr entrant) participants choice

@[inline] def settlePool (pool oracle evidence : AccountView) : SolanaM Unit := do
  let status ← AccountView.readDataU64 pool 0
  SolanaM.require (status == HeadToHead.offered) Err.invalidAccountData
  let yesCount ← AccountView.readDataU64 pool yesCountOffset
  let noCount ← AccountView.readDataU64 pool noCountOffset
  SolanaM.require (yesCount > 0 && noCount > 0) Err.invalidAccountData
  let cutoff ← AccountView.readDataU64 pool cutoffOffset
  let resolveBy ← AccountView.readDataU64 pool resolveByOffset
  let now ← getClockSlot
  HeadToHead.requireSettlement HeadToHead.accepted now cutoff resolveBy
  requireBoundEvidence pool evidence cutoff
  let data := AccountView.dataPtr pool
  requireOutsideWallets data (AccountView.keyPtr oracle) maxParticipants.toNat
  let evidenceStatus ← AccountView.readDataU64 evidence 0
  let decisionSlot ← AccountView.readDataU64 evidence ConditionalAction.decisionSlotOffset
  let fee ← AccountView.readDataU64 pool feeOffset
  let (outcome, credit) ← HeadToHead.resultAndFee evidenceStatus decisionSlot cutoff fee
  pubkeyCopy (data + oracleOffset) (AccountView.keyPtr oracle)
  AccountView.writeDataU64 pool creditOffset credit
  AccountView.writeDataU64 pool decisionSlotOffset now
  AccountView.writeDataU64 pool 0 outcome

@[inline] def voidPool (pool : AccountView) : SolanaM Unit := do
  let status ← AccountView.readDataU64 pool 0
  SolanaM.require (status == HeadToHead.offered) Err.invalidAccountData
  let yesCount ← AccountView.readDataU64 pool yesCountOffset
  let noCount ← AccountView.readDataU64 pool noCountOffset
  let deadline ← AccountView.readDataU64 pool
    (if yesCount == 0 || noCount == 0 then joinByOffset else resolveByOffset)
  let now ← getClockSlot
  SolanaM.require (deadline <= now) HeadToHead.outsideWindow
  AccountView.writeDataU64 pool decisionSlotOffset now
  AccountView.writeDataU64 pool 0 HeadToHead.voided

def entrypoint (input : Ptr) : SolanaM Unit := do
  let count ← Input.numAccounts input
  if count == 1 then
    let (pool, ix, program) ← Input.parse1 input
    ForecastMarket.requireOwnedAccount pool program recordSize
    AccountView.requireWritable pool
    SolanaM.require (ix.len == 8) Err.invalidInstructionData
    let op ← loadU64 ix.ptr 0
    SolanaM.require (op == 4) Err.invalidInstructionData
    voidPool pool
  else
    SolanaM.require (count == 3) Err.invalidArgument
    let (pool, party, evidence, ix, program) ← Input.parse3 input
    ForecastMarket.requireOwnedAccount pool program recordSize
    AccountView.requireWritable pool
    AccountView.requireNonDup party
    AccountView.requireSigner party
    SolanaM.require (ix.len >= 8) Err.invalidInstructionData
    let op ← loadU64 ix.ptr 0
    if op == 3 then
      SolanaM.require (ix.len == 8) Err.invalidInstructionData
      settlePool pool party evidence
    else
      SolanaM.require (ix.len == 120) Err.invalidInstructionData
      let choice ← loadU64 ix.ptr 8
      ForecastMarket.requireOutcome choice
      if op == 1 then openPool pool party evidence ix choice
      else if op == 2 then joinPool pool party evidence ix choice
      else SolanaM.fail Err.invalidInstructionData

end Foundra.OraclePool
