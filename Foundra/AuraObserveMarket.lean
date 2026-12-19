import Foundra.AuraObserveEvent
import Foundra.AuraScoreMarket

/-! V8. Both parties bind the event and the SHA-256 digest of the nine
    observation keys. Advisory disputes cannot override the observation
    certificate. The review deadline is the earliest settlement slot. -/
set_option warningAsError true
open LeanSVM
namespace Foundra.AuraObserveMarket

abbrev schemaVersion : UInt64 := 8
abbrev pdaTag : UInt32 := 0x38525541 -- AUR8
abbrev openTermsSize : UInt64 := 488
abbrev eventOffset : UInt64 := 1120
abbrev rosterOffset : UInt64 := 1152
abbrev recordSize : UInt64 := 1184
open AuraScoreMarket (sourcesOffset scoresOffset checkSources recordScore)
open AuraIndependentMarket (reserveOffset recipientOffset releasedOffset payOnce payment)

-- An omitted record is an invalid instruction. An unrelated, malformed or
-- incorrectly timed record is an error, never evidence supporting a refund.
@[noinline] def checkIdentity (event : AccountView) (program key roster terms : Ptr) :
    SolanaM Unit := do
  ForecastMarket.requireOwnedAccount event program 672
  requireKeyEq (AccountView.keyPtr event) key Err.invalidAccountData
  requireKeyEq (AccountView.dataPtr event + 48) roster Err.invalidAccountData
  requireKeyEq (AccountView.dataPtr event + 16) terms Err.invalidAccountData
  let version ← AccountView.readDataU64 event 0
  SolanaM.require (version == schemaVersion) Err.invalidAccountData

@[noinline] def checkWindow (event : AccountView) (cutoff deadline : UInt64) : SolanaM Unit := do
  let start ← AccountView.readDataU64 event 80
  let stop ← AccountView.readDataU64 event 88
  SolanaM.require (start == cutoff && stop == deadline && start < stop) Err.invalidAccountData

@[noinline] def separateObservers (p ix yesKey noKey : Ptr) : SolanaM Unit := do
  AuraChallengeMarket.checkRoster p yesKey noKey
  AuraObserveEvent.separate p (ix + 112)
  AuraObserveEvent.separate p (ix + 224)
  AuraObserveEvent.separate p (ix + 328)

@[noinline] def checkOpeningEvent (event : AccountView) (ix program yesKey noKey : Ptr) :
    SolanaM Unit := do
  let roster := ix + 456
  checkIdentity event program (ix + 424) roster (ix + 48)
  let cutoff ← loadU64 ix 16
  let deadline ← loadU64 ix 216
  checkWindow event cutoff deadline
  let flag ← AccountView.readDataU64 event 8
  SolanaM.require (flag == 0) Err.invalidAccountData
  let p := AccountView.dataPtr event + 96
  separateObservers p ix yesKey noKey
  separateObservers (p + 96) ix yesKey noKey
  separateObservers (p + 192) ix yesKey noKey

@[noinline] def requireRent (deposit reserve : UInt64) : SolanaM Unit := do
  let (rate, multiplier) ← AuraChallengeMarket.readRentRate
  let unit ← checkedMul64 rate multiplier
  let storage ← checkedMul64 (recordSize + 128) unit
  let wallet ← checkedMul64 128 unit
  SolanaM.require (deposit == storage && reserve == wallet) Err.accountNotRentExempt

@[noinline] def openingSeed (ix yesKey noKey out : Ptr) : SolanaM Unit :=
  AuraChallengeMarket.openingSeedFor openTermsSize ix yesKey noKey out

@[noinline] def createMarket (record payer system : AccountView) (program seed : Ptr)
    (deposit : UInt64) : SolanaM Unit := do
  AccountView.requireNonDup record
  AccountView.requireWritable record
  requireKeyEq (AccountView.ownerPtr record) (AccountView.keyPtr system) Err.illegalOwner
  let size ← AccountView.dataLen record
  SolanaM.require (size == 0) Err.accountAlreadyInitialized
  let present ← AccountView.lamports record
  if present < deposit then
    CPI.systemTransfer system payer record (deposit - present)
  CPI.systemAllocateSigned system record recordSize pdaTag seed AuraProofMarket.pdaBump
  CPI.systemAssignSigned system record program pdaTag seed AuraProofMarket.pdaBump

@[inline] def openMarket (record yesWallet noWallet system event : AccountView) (ix : LeanSVM.ByteSlice)
    (program : Ptr) : SolanaM Unit := do
  let (yesStake, noStake) ← AuraChallengeMarket.checkOpening yesWallet noWallet system ix
  let reserve ← loadU64 ix.ptr 320
  let deposit ← loadU64 ix.ptr openTermsSize
  requireRent deposit reserve
  let yesDebit ← checkedAdd64 yesStake reserve
  let noDebit ← checkedAdd64 noStake reserve
  let escrow ← checkedAdd64 yesDebit noDebit
  let _ ← checkedAdd64 escrow deposit
  let yesKey := AccountView.keyPtr yesWallet
  let noKey := AccountView.keyPtr noWallet
  checkSources ix.ptr yesKey noKey
  checkOpeningEvent event ix.ptr program yesKey noKey
  let seed ← stackAlloc 32
  openingSeed ix.ptr yesKey noKey seed
  createMarket record yesWallet system program seed deposit
  CPI.systemTransfer system yesWallet record yesDebit
  CPI.systemTransfer system noWallet record noDebit
  memcpy (AccountView.dataPtr record + sourcesOffset) (ix.ptr + 328) 96
  memcpy (AccountView.dataPtr record + eventOffset) (ix.ptr + 424) 64
  AccountView.writeDataU64 record reserveOffset reserve
  AuraChallengeMarket.writeTerms record ix yesKey noKey schemaVersion

@[inline] def requireVersion (record : AccountView) : SolanaM Unit := do
  let version ← AccountView.readDataU64 record AuraProofMarket.versionOffset
  SolanaM.require (version == schemaVersion) Err.invalidAccountData

@[inline] def requireLive (record : AccountView) : SolanaM Unit := do
  requireVersion record
  PublicMarket.requireStatus record DirectRange.live

@[noinline] def submit (record signer : AccountView) (ix : LeanSVM.ByteSlice) (program : Ptr) : SolanaM Unit := do
  PublicMarket.writableOwned record program recordSize
  requireLive record
  AuraChallengeMarket.submitEvidence record signer ix

@[noinline] def attest (record source : AccountView) (ix : LeanSVM.ByteSlice) (program : Ptr) :
    SolanaM Unit := do
  PublicMarket.writableOwned record program recordSize
  requireLive record
  AccountView.requireNonDup source
  AccountView.requireSigner source
  let data := AccountView.dataPtr record
  let op ← loadU64 ix.ptr 0
  let index ← loadU64 ix.ptr 8
  SolanaM.require (op == 7 && index < 3) Err.invalidInstructionData
  requireKeyEq (AccountView.keyPtr source) (data + sourcesOffset + index * 32) Err.invalidInstructionData
  requireKeyEq (ix.ptr + 16) (data + AuraProofMarket.termsOffset) Err.invalidInstructionData
  let now ← getClockSlot
  let cutoff ← loadU64 data DirectRange.cutoffOffset
  let deadline ← loadU64 data AuraChallengeMarket.resolveByOffset
  AuraProofMarket.requireReportWindow now cutoff deadline
  let a ← loadU64 ix.ptr 48
  let b ← loadU64 ix.ptr 56
  recordScore (data + scoresOffset + index * 24) a b

-- Both finalize and pay independently recount the locked evidence.
@[noinline] def score (event : AccountView) : SolanaM UInt64 := do
  let flag ← AccountView.readDataU64 event 8
  let result ← AuraObserveEvent.tally event
  SolanaM.require (flag == 1 && result != 0) Err.invalidAccountData
  return result

@[noinline] def decision (record event : AccountView) (program : Ptr) : SolanaM UInt64 := do
  let data := AccountView.dataPtr record
  checkIdentity event program (data + eventOffset) (data + rosterOffset) (data + AuraProofMarket.termsOffset)
  let cutoff ← AccountView.readDataU64 record DirectRange.cutoffOffset
  let deadline ← AccountView.readDataU64 record AuraChallengeMarket.resolveByOffset
  checkWindow event cutoff deadline
  score event

@[noinline] def finalize (record event : AccountView) (program : Ptr) : SolanaM Unit := do
  PublicMarket.writableOwned record program recordSize
  requireLive record
  let status ← decision record event program
  let deadline ← AccountView.readDataU64 record AuraChallengeMarket.resolveByOffset
  let now ← getClockSlot
  SolanaM.require (deadline <= now) PositionTrading.outsideTradingWindow
  AccountView.writeDataU64 record DirectRange.finalSlotOffset now
  AccountView.writeDataU64 record 0 status

@[noinline] def release (record wallet event : AccountView) (program : Ptr) (side : UInt64) : SolanaM Unit := do
  PublicMarket.writableOwned record program recordSize
  requireVersion record
  SolanaM.require (side < 2) Err.invalidInstructionData
  let status ← AccountView.readDataU64 record 0
  SolanaM.require (status != DirectRange.live) Err.invalidAccountData
  -- Re-evaluate on every release. A status word alone cannot authorize a payment.
  let expected ← decision record event program
  SolanaM.require (status == expected) Err.invalidAccountData
  AccountView.requireNonDup wallet
  AccountView.requireWritable wallet
  requireKeyEq (AccountView.keyPtr wallet) (AccountView.dataPtr record + recipientOffset side) Err.invalidArgument
  let y ← AccountView.readDataU64 record DirectRange.yesStakeOffset
  let n ← AccountView.readDataU64 record DirectRange.noStakeOffset
  let reserve ← AccountView.readDataU64 record reserveOffset
  let amount ← payment status side y n reserve
  payOnce record wallet (releasedOffset side) amount

def entrypoint (input : Ptr) : SolanaM Unit := do
  let count ← Input.numAccounts input
  if count == 5 then
    let (record, yesWallet, noWallet, system, event, ix, program) ← Input.parse5 input
    SolanaM.require (ix.len == openTermsSize + 8) Err.invalidInstructionData
    let op ← loadU64 ix.ptr 0
    SolanaM.require (op == 1) Err.invalidInstructionData
    openMarket record yesWallet noWallet system event ix program
  else if count == 3 then
    let (record, wallet, event, ix, program) ← Input.parse3 input
    SolanaM.require (ix.len == 16) Err.invalidInstructionData
    let op ← loadU64 ix.ptr 0
    SolanaM.require (op == 6) Err.invalidInstructionData
    let side ← loadU64 ix.ptr 8
    release record wallet event program side
  else if count == 1 then
    let (event, ix, program) ← Input.parse1 input
    if ix.len == 344 then
      AuraObserveEvent.initializeEvent event ix.ptr program
    else
      SolanaM.require (ix.len == 40) Err.invalidInstructionData
      AuraObserveEvent.freeze event ix.ptr program
  else
    SolanaM.require (count == 2) Err.invalidArgument
    let (record, other, ix, program) ← Input.parse2 input
    if ix.len == 88 then
      submit record other ix program
    else if ix.len == 64 then
      let op ← loadU64 ix.ptr 0
      if op == 9 then
        AuraObservePost.publish record other ix program
      else
        attest record other ix program
    else
      SolanaM.require (ix.len == 8) Err.invalidInstructionData
      let op ← loadU64 ix.ptr 0
      SolanaM.require (op == 3) Err.invalidInstructionData
      finalize record other program

end Foundra.AuraObserveMarket
