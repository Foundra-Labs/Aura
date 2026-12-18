import Foundra.AuraScoreRule

/-! A separate local research program for the prediction A outscores B.
    The three source keys sign raw final scores for a single market. Neither
    the publisher pair nor a review pair can override the score rule. -/
set_option warningAsError true
open LeanSVM
namespace Foundra.AuraScoreMarket

abbrev schemaVersion : UInt64 := 6
abbrev pdaTag : UInt32 := 0x36525541 -- AUR6
abbrev openTermsSize : UInt64 := 424
abbrev sourcesOffset : UInt64 := 952
abbrev scoresOffset : UInt64 := 1048
abbrev recordSize : UInt64 := 1120
open AuraIndependentMarket (reserveOffset recipientOffset releasedOffset payOnce payment)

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

@[noinline] def checkSources (ix yesKey noKey : Ptr) : SolanaM Unit := do
  let sources := ix + 328
  AuraChallengeMarket.checkRoster sources yesKey noKey
  AuraChallengeMarket.separateReviewer sources (ix + 112)
  AuraChallengeMarket.separateReviewer (sources + 32) (ix + 112)
  AuraChallengeMarket.separateReviewer (sources + 64) (ix + 112)
  AuraChallengeMarket.separateReviewer sources (ix + 224)
  AuraChallengeMarket.separateReviewer (sources + 32) (ix + 224)
  AuraChallengeMarket.separateReviewer (sources + 64) (ix + 224)

@[noinline] def openMarket (record yesWallet noWallet system : AccountView) (ix : LeanSVM.ByteSlice)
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
  let seed ← stackAlloc 32
  openingSeed ix.ptr yesKey noKey seed
  createMarket record yesWallet system program seed deposit
  CPI.systemTransfer system yesWallet record yesDebit
  CPI.systemTransfer system noWallet record noDebit
  memcpy (AccountView.dataPtr record + sourcesOffset) (ix.ptr + 328) 96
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

-- A second, incompatible signed score permanently invalidates that row.
-- An identical submission is idempotent, including after a conflict.
@[noinline] def recordScore (row a b : UInt64) : SolanaM Unit := do
  let flag ← loadU64 row 0
  if flag == 0 then
    storeU64 row 8 a
    storeU64 row 16 b
    storeU64 row 0 1
  else
    let previousA ← loadU64 row 8
    let previousB ← loadU64 row 16
    if previousA != a || previousB != b then storeU64 row 0 2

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

-- The digest in both matching votes must be SHA-256 of exactly
-- termsHash || firstSource.scoreA_le64 || firstSource.scoreB_le64.
@[noinline] def candidate (data : Ptr) : SolanaM UInt64 := do
  let disputed ← AuraChallengeMarket.challenged (data + AuraChallengeMarket.challengesOffset)
  let votes := if disputed then data + AuraChallengeMarket.reviewsOffset
    else data + AuraProofMarket.votesOffset
  let pair ← AuraChallengeMarket.proposalAt votes
  if pair == 0 then return 0
  let descriptors ← stackAlloc 32
  storeU64 descriptors 0 (data + AuraProofMarket.termsOffset)
  storeU64 descriptors 8 32
  storeU64 descriptors 16 (data + scoresOffset + 8)
  storeU64 descriptors 24 16
  let digest ← stackAlloc 32
  let result ← sha256 descriptors 2 digest
  SolanaM.require (result == 0) Err.invalidArgument
  let matchesScore ← pubkeyEq digest (pair + 16)
  if !matchesScore then return 0
  loadU64 pair 0

@[noinline] def scoreStatus (data proposed : UInt64) : SolanaM UInt64 := do
  let p := data + scoresOffset
  let fa ← loadU64 p 0
  let a ← loadU64 p 8
  let b ← loadU64 p 16
  let fb ← loadU64 p 24
  let c ← loadU64 p 32
  let d ← loadU64 p 40
  let fc ← loadU64 p 48
  let e ← loadU64 p 56
  let f ← loadU64 p 64
  return AuraScoreRule.decideScore proposed (if proposed == 0 then 0 else 1) fa a b fb c d fc e f

@[noinline] def decision (data : Ptr) : SolanaM UInt64 := do
  let proposed ← candidate data
  scoreStatus data proposed

@[noinline] def finalize (record : AccountView) (program : Ptr) : SolanaM Unit := do
  PublicMarket.writableOwned record program recordSize
  requireLive record
  let now ← getClockSlot
  let deadline ← AccountView.readDataU64 record AuraChallengeMarket.resolveByOffset
  SolanaM.require (deadline <= now) PositionTrading.outsideTradingWindow
  let status ← decision (AccountView.dataPtr record)
  AccountView.writeDataU64 record DirectRange.finalSlotOffset now
  AccountView.writeDataU64 record 0 status

@[noinline] def release (record wallet : AccountView) (program : Ptr) (side : UInt64) : SolanaM Unit := do
  PublicMarket.writableOwned record program recordSize
  requireVersion record
  SolanaM.require (side < 2) Err.invalidInstructionData
  let status ← AccountView.readDataU64 record 0
  SolanaM.require (status != DirectRange.live) Err.invalidAccountData
  -- Re-evaluate on every release. A status word alone cannot authorize a payment.
  let expected ← decision (AccountView.dataPtr record)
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
  if count == 4 then
    let (record, yesWallet, noWallet, system, ix, program) ← Input.parse4 input
    SolanaM.require (ix.len == openTermsSize + 8) Err.invalidInstructionData
    let op ← loadU64 ix.ptr 0
    SolanaM.require (op == 1) Err.invalidInstructionData
    openMarket record yesWallet noWallet system ix program
  else if count == 2 then
    let (record, other, ix, program) ← Input.parse2 input
    if ix.len == 88 then
      submit record other ix program
    else if ix.len == 64 then
      attest record other ix program
    else
      SolanaM.require (ix.len == 16) Err.invalidInstructionData
      let op ← loadU64 ix.ptr 0
      SolanaM.require (op == 6) Err.invalidInstructionData
      let side ← loadU64 ix.ptr 8
      release record other program side
  else
    SolanaM.require (count == 1) Err.invalidArgument
    let (record, ix, program) ← Input.parse1 input
    SolanaM.require (ix.len == 8) Err.invalidInstructionData
    let op ← loadU64 ix.ptr 0
    SolanaM.require (op == 3) Err.invalidInstructionData
    finalize record program

end Foundra.AuraScoreMarket
