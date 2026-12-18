import Foundra.AuraProofMarket

set_option warningAsError true

open LeanSVM

namespace Foundra.AuraChallengeMarket

-- V4 is a separate program. The first 432 bytes use the v3 report layout.
abbrev schemaVersion : UInt64 := 4
abbrev pdaTag : UInt32 := 0x34525541 -- AUR4
abbrev openTermsSize : UInt64 := 320
abbrev challengeByOffset : UInt64 := 432
abbrev resolveByOffset : UInt64 := 440
abbrev reviewersOffset : UInt64 := 448
abbrev challengesOffset : UInt64 := 544
abbrev challengeSize : UInt64 := 80
abbrev reviewsOffset : UInt64 := 784
abbrev recordSize : UInt64 := 928
abbrev refundedDispute : UInt64 := 6

@[inline] def openingSeedFor (termsSize : UInt64) (ix yesKey noKey out : Ptr) : SolanaM Unit := do
  let descriptors ← stackAlloc 48
  storeU64 descriptors 0 ix
  storeU64 descriptors 8 termsSize
  storeU64 descriptors 16 yesKey
  storeU64 descriptors 24 32
  storeU64 descriptors 32 noKey
  storeU64 descriptors 40 32
  let result ← sha256 descriptors 3 out
  SolanaM.require (result == 0) Err.invalidArgument

@[noinline] def openingSeed (ix yesKey noKey out : Ptr) : SolanaM Unit :=
  openingSeedFor openTermsSize ix yesKey noKey out

@[inline] def readRentRate : SolanaM (UInt64 × UInt64) := do
  let rent ← stackAlloc 24
  let result ← getRent rent
  SolanaM.require (result == 0) Err.invalidArgument
  let rate ← loadU64 rent 0
  let threshold ← loadU64 rent 8
  let multiplier : UInt64 := if threshold == 0x3ff0000000000000 then 1
    else if threshold == 0x4000000000000000 then 2 else 0
  SolanaM.require (multiplier != 0 && rate > 0) Err.invalidAccountData
  return (rate, multiplier)

@[noinline] def requireRentDeposit (deposit : UInt64) : SolanaM Unit := do
  let (rate, multiplier) ← readRentRate
  let storage ← checkedMul64 (recordSize + 128) rate
  let minimum ← checkedMul64 storage multiplier
  SolanaM.require (deposit == minimum) Err.accountNotRentExempt

@[noinline] def createMarket (record payer system : AccountView) (program seed : Ptr)
    (deposit : UInt64) : SolanaM Unit := do
  AccountView.requireNonDup record
  AccountView.requireWritable record
  requireKeyEq (AccountView.ownerPtr record) (AccountView.keyPtr system) Err.illegalOwner
  let size ← AccountView.dataLen record
  SolanaM.require (size == 0) Err.accountAlreadyInitialized
  requireRentDeposit deposit
  let present ← AccountView.lamports record
  if present < deposit then
    CPI.systemTransfer system payer record (deposit - present)
  CPI.systemAllocateSigned system record recordSize pdaTag seed AuraProofMarket.pdaBump
  CPI.systemAssignSigned system record program pdaTag seed AuraProofMarket.pdaBump

@[noinline] def checkRoster (roster yesKey noKey : Ptr) : SolanaM Unit := do
  AuraProofMarket.checkPublisher roster yesKey noKey
  AuraProofMarket.checkPublisher (roster + 32) yesKey noKey
  AuraProofMarket.checkPublisher (roster + 64) yesKey noKey
  requireKeyNe roster (roster + 32) Err.invalidInstructionData
  requireKeyNe roster (roster + 64) Err.invalidInstructionData
  requireKeyNe (roster + 32) (roster + 64) Err.invalidInstructionData

@[noinline] def separateReviewer (reviewer publishers : Ptr) : SolanaM Unit := do
  requireKeyNe reviewer publishers Err.invalidInstructionData
  requireKeyNe reviewer (publishers + 32) Err.invalidInstructionData
  requireKeyNe reviewer (publishers + 64) Err.invalidInstructionData

@[inline] def checkOpening (yesWallet noWallet system : AccountView) (ix : LeanSVM.ByteSlice) :
    SolanaM (UInt64 × UInt64) := do
  AccountView.requireNonDup yesWallet
  AccountView.requireNonDup noWallet
  AccountView.requireWritable yesWallet
  AccountView.requireWritable noWallet
  AuraProofMarket.requireBothWallets yesWallet noWallet
  AccountView.requireNonDup system
  CPI.checkSystemProg system
  let acceptBy ← loadU64 ix.ptr 8
  let cutoff ← loadU64 ix.ptr 16
  let reportBy ← loadU64 ix.ptr 24
  let challengeBy ← loadU64 ix.ptr 208
  let resolveBy ← loadU64 ix.ptr 216
  let now ← getClockSlot
  SolanaM.require (now < acceptBy && acceptBy <= cutoff && cutoff < reportBy &&
    reportBy < challengeBy && challengeBy < resolveBy) PositionTrading.outsideTradingWindow
  let yesStake ← loadU64 ix.ptr 32
  let noStake ← loadU64 ix.ptr 40
  SolanaM.require (yesStake > 0 && noStake > 0) Err.invalidArgument
  let _ ← checkedAdd64 yesStake noStake
  ForecastMarket.requireDigest (ix.ptr + 48)
  ForecastMarket.requireDigest (ix.ptr + 80)
  let yesKey := AccountView.keyPtr yesWallet
  let noKey := AccountView.keyPtr noWallet
  let publishers := ix.ptr + 112
  let reviewers := ix.ptr + 224
  checkRoster publishers yesKey noKey
  checkRoster reviewers yesKey noKey
  separateReviewer reviewers publishers
  separateReviewer (reviewers + 32) publishers
  separateReviewer (reviewers + 64) publishers
  return (yesStake, noStake)

@[inline] def writeTerms (record : AccountView) (ix : LeanSVM.ByteSlice)
    (yesKey noKey : Ptr) (schemaVersion : UInt64) : SolanaM Unit := do
  let data := AccountView.dataPtr record
  memcpy (data + DirectRange.acceptByOffset) (ix.ptr + 8) 40
  pubkeyCopy (data + DirectRange.yesWalletOffset) yesKey
  pubkeyCopy (data + DirectRange.noWalletOffset) noKey
  memcpy (data + AuraProofMarket.termsOffset) (ix.ptr + 48) 160
  memcpy (data + challengeByOffset) (ix.ptr + 208) 112
  AccountView.writeDataU64 record AuraProofMarket.versionOffset schemaVersion
  AccountView.writeDataU64 record 0 DirectRange.live

@[noinline] def openMarket (record yesWallet noWallet system : AccountView) (ix : LeanSVM.ByteSlice)
    (program : Ptr) : SolanaM Unit := do
  let (yesStake, noStake) ← checkOpening yesWallet noWallet system ix
  let yesKey := AccountView.keyPtr yesWallet
  let noKey := AccountView.keyPtr noWallet
  let seed ← stackAlloc 32
  openingSeed ix.ptr yesKey noKey seed
  let deposit ← loadU64 ix.ptr openTermsSize
  createMarket record yesWallet system program seed deposit
  CPI.systemTransfer system yesWallet record yesStake
  CPI.systemTransfer system noWallet record noStake
  writeTerms record ix yesKey noKey schemaVersion

@[inline] def requireLive (record : AccountView) : SolanaM Unit := do
  let version ← AccountView.readDataU64 record AuraProofMarket.versionOffset
  SolanaM.require (version == schemaVersion) Err.invalidAccountData
  PublicMarket.requireStatus record DirectRange.live

-- A proposal is the exact pair in two reports. Return the matching vote's
-- address so the candidate check can compare the digest as well as the verdict.
@[noinline] def proposalAt (votes : Ptr) : SolanaM Ptr := do
  let second := votes + AuraProofMarket.voteSize
  let third := second + AuraProofMarket.voteSize
  let ab ← AuraProofMarket.matchingVerdict votes second
  if ab != 0 then return votes
  let ac ← AuraProofMarket.matchingVerdict votes third
  if ac != 0 then return votes
  let bc ← AuraProofMarket.matchingVerdict second third
  return if bc != 0 then second else 0

@[noinline] def challenged (entries : Ptr) : SolanaM Bool := do
  let a ← loadU64 entries 0
  let b ← loadU64 entries challengeSize
  let c ← loadU64 entries (2 * challengeSize)
  return a != 0 || b != 0 || c != 0

@[noinline] def samePair (entry : Ptr) (verdict : UInt64) (digest : Ptr) : SolanaM Bool := do
  let stored ← loadU64 entry 0
  if stored != verdict then return false
  pubkeyEq (entry + 16) digest

@[noinline] def requireAlternative (entries : Ptr) (verdict : UInt64) (digest : Ptr) : SolanaM Unit := do
  let a ← samePair entries verdict digest
  let b ← samePair (entries + challengeSize) verdict digest
  let c ← samePair (entries + 2 * challengeSize) verdict digest
  SolanaM.require (a || b || c) Err.invalidInstructionData

@[noinline] def challengeIndex (data key : Ptr) : SolanaM UInt64 := do
  let yes ← pubkeyEq key (data + DirectRange.yesWalletOffset)
  if yes then return 0
  let no ← pubkeyEq key (data + DirectRange.noWalletOffset)
  return if no then 1 else 2

@[noinline] def writeVote (entry : Ptr) (verdict now : UInt64) (digest : Ptr) : SolanaM Unit := do
  let stored ← loadU64 entry 0
  AuraProofMarket.requireReport stored
  storeU64 entry 0 verdict
  storeU64 entry 8 now
  pubkeyCopy (entry + 16) digest

-- Freeze the original reports first, then freeze the challenges before review.
-- Reserving both party slots keeps a public challenger from blocking either side.
@[inline] def submitEvidence (record signer : AccountView) (ix : LeanSVM.ByteSlice) : SolanaM Unit := do
  AccountView.requireNonDup signer
  AccountView.requireSigner signer
  let op ← loadU64 ix.ptr 0
  let index ← loadU64 ix.ptr 8
  SolanaM.require (index < 3) Err.invalidInstructionData
  let verdict ← loadU64 ix.ptr 16
  SolanaM.require (verdict == DirectRange.paidYes || verdict == DirectRange.paidNo ||
    verdict == DirectRange.refundedInconclusive) Err.invalidInstructionData
  let data := AccountView.dataPtr record
  let key := AccountView.keyPtr signer
  let digest := ix.ptr + 56
  requireKeyEq (ix.ptr + 24) (data + AuraProofMarket.termsOffset) Err.invalidInstructionData
  ForecastMarket.requireDigest digest
  let now ← getClockSlot
  let reportBy ← loadU64 data DirectRange.resolveByOffset
  let votes := data + AuraProofMarket.votesOffset
  if op == 2 then
    let cutoff ← loadU64 data DirectRange.cutoffOffset
    AuraProofMarket.requireReportWindow now cutoff reportBy
    requireKeyEq key (data + AuraProofMarket.rosterOffset + index * 32) Err.invalidInstructionData
    writeVote (votes + index * AuraProofMarket.voteSize) verdict now digest
  else
    let proposal ← proposalAt votes
    SolanaM.require (proposal != 0) Err.invalidAccountData
    let original ← samePair proposal verdict digest
    let challengeBy ← loadU64 data challengeByOffset
    let entries := data + challengesOffset
    if op == 4 then
      AuraProofMarket.requireReportWindow now reportBy challengeBy
      let position ← challengeIndex data key
      SolanaM.require (index == position && !original) Err.invalidInstructionData
      let entry := entries + index * challengeSize
      writeVote entry verdict now digest
      pubkeyCopy (entry + 48) key
    else
      SolanaM.require (op == 5) Err.invalidInstructionData
      let resolveBy ← loadU64 data resolveByOffset
      AuraProofMarket.requireReportWindow now challengeBy resolveBy
      requireKeyEq key (data + reviewersOffset + index * 32) Err.invalidInstructionData
      let disputed ← challenged entries
      SolanaM.require disputed Err.invalidAccountData
      if !original then requireAlternative entries verdict digest
      writeVote (data + reviewsOffset + index * AuraProofMarket.voteSize) verdict now digest

@[noinline] def submit (record signer : AccountView) (ix : LeanSVM.ByteSlice) (program : Ptr) : SolanaM Unit := do
  PublicMarket.writableOwned record program recordSize
  requireLive record
  submitEvidence record signer ix

@[inline] def reviewStatus (verdict : UInt64) : UInt64 :=
  if verdict == 0 then refundedDispute else verdict

-- The disputed branch has no fallback to the provisional outcome.
@[noinline] def closeStatus (data : Ptr) (now : UInt64) : SolanaM UInt64 := do
  let reportBy ← loadU64 data DirectRange.resolveByOffset
  SolanaM.require (reportBy <= now) PositionTrading.outsideTradingWindow
  let disputed ← challenged (data + challengesOffset)
  if disputed then
    let resolveBy ← loadU64 data resolveByOffset
    SolanaM.require (resolveBy <= now) PositionTrading.outsideTradingWindow
    let verdict ← AuraProofMarket.acceptedVerdict (data + reviewsOffset)
    return reviewStatus verdict
  let proposal ← AuraProofMarket.acceptedVerdict (data + AuraProofMarket.votesOffset)
  if proposal == 0 then return DirectRange.refundedExpired
  let challengeBy ← loadU64 data challengeByOffset
  SolanaM.require (challengeBy <= now) PositionTrading.outsideTradingWindow
  return proposal

@[inline] def credits (status yesStake noStake pot : UInt64) : UInt64 × UInt64 :=
  let decision := if status == DirectRange.paidYes then IntervalEvidence.yes
    else if status == DirectRange.paidNo then IntervalEvidence.no else IntervalEvidence.inconclusive
  let (_, yesAmount, noAmount) := DirectRange.payoutPlan decision yesStake noStake pot
  (yesAmount, noAmount)

theorem unresolvedReturnsOriginalStakes (yesStake noStake pot : UInt64) :
    credits (reviewStatus 0) yesStake noStake pot = (yesStake, noStake) := by
  simp [credits, reviewStatus, refundedDispute, DirectRange.paidYes, DirectRange.paidNo,
    DirectRange.payoutPlan, IntervalEvidence.inconclusive, IntervalEvidence.yes, IntervalEvidence.no]

@[noinline] def closeMarket (record yesWallet noWallet : AccountView) (program : Ptr) : SolanaM Unit := do
  PublicMarket.writableOwned record program recordSize
  requireLive record
  DirectRange.requireWallets record yesWallet noWallet
  let now ← getClockSlot
  let status ← closeStatus (AccountView.dataPtr record) now
  let yesStake ← AccountView.readDataU64 record DirectRange.yesStakeOffset
  let noStake ← AccountView.readDataU64 record DirectRange.noStakeOffset
  let pot ← checkedAdd64 yesStake noStake
  let (yesAmount, noAmount) := credits status yesStake noStake pot
  DirectRange.finish record yesWallet noWallet status yesAmount noAmount now

def entrypoint (input : Ptr) : SolanaM Unit := do
  let count ← Input.numAccounts input
  if count == 4 then
    let (record, yesWallet, noWallet, system, ix, program) ← Input.parse4 input
    SolanaM.require (ix.len == openTermsSize + 8) Err.invalidInstructionData
    let op ← loadU64 ix.ptr 0
    SolanaM.require (op == 1) Err.invalidInstructionData
    openMarket record yesWallet noWallet system ix program
  else if count == 2 then
    let (record, signer, ix, program) ← Input.parse2 input
    SolanaM.require (ix.len == 88) Err.invalidInstructionData
    submit record signer ix program
  else
    SolanaM.require (count == 3) Err.invalidArgument
    let (record, yesWallet, noWallet, ix, program) ← Input.parse3 input
    SolanaM.require (ix.len == 8) Err.invalidInstructionData
    let op ← loadU64 ix.ptr 0
    SolanaM.require (op == 3) Err.invalidInstructionData
    closeMarket record yesWallet noWallet program

/-- For a challenged account the only effective verdict comes from the review
    entries. Before the signed resolution slot the close guard always fails. -/
theorem disputedCloseUsesReviews (data : Ptr) (now verdict : UInt64) (state : SvmState)
    (reported : state.readU64 (data + DirectRange.resolveByOffset) ≤ now)
    (disputed : challenged (data + challengesOffset) state = .ok true state)
    (reviewed : AuraProofMarket.acceptedVerdict (data + reviewsOffset) state = .ok verdict state) :
    closeStatus data now state =
      if state.readU64 (data + resolveByOffset) ≤ now then .ok (reviewStatus verdict) state
      else .err PositionTrading.outsideTradingWindow state := by
  simp only [closeStatus, loadU64, rawLoadU64, bind, SolanaM.bind, SolanaM.require,
    decide_eq_true_eq, reported, ↓reduceIte, SolanaM.pure, disputed, pure]
  by_cases expired : state.readU64 (data + resolveByOffset) ≤ now <;>
    simp [expired, SolanaM.pure, SolanaM.fail, reviewed]

theorem sealedMarketRejectsSubmissionsAndClosing (record signer yesWallet noWallet : AccountView)
    (ix : LeanSVM.ByteSlice) (program : Ptr) (state : SvmState)
    (owned : PublicMarket.writableOwned record program recordSize state = .ok () state)
    (version : state.readU64 (record + (ABI.accDataOffset + AuraProofMarket.versionOffset)) = schemaVersion)
    (sealed : state.readU64 (record + ABI.accDataOffset) ≠ DirectRange.live) :
    SolanaM.runEntry (submit record signer ix program) state = (Err.invalidAccountData, state) ∧
      SolanaM.runEntry (closeMarket record yesWallet noWallet program) state = (Err.invalidAccountData, state) := by
  have guarded : requireLive record state = .err Err.invalidAccountData state := by
    simp [requireLive, PublicMarket.requireStatus, AccountView.readDataU64, rawLoadU64,
      bind, SolanaM.bind, SolanaM.pure, SolanaM.require, SolanaM.fail, version, sealed]
  simp [submit, closeMarket, SolanaM.runEntry, bind, SolanaM.bind, owned, guarded]

end Foundra.AuraChallengeMarket
