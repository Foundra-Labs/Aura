import Foundra.AuraChallengeMarket

/-! V5 keeps the V4 review rules. Finalizing a wager touches only its escrow.
    Each payment can then be delivered independently to the original key.
    Each side funds its own refundable minimum for a zero-data wallet. -/
set_option warningAsError true
open LeanSVM
namespace Foundra.AuraIndependentMarket

abbrev schemaVersion : UInt64 := 5
abbrev pdaTag : UInt32 := 0x35525541 -- AUR5
abbrev openTermsSize : UInt64 := 328
abbrev reserveOffset : UInt64 := 928
abbrev yesReleasedOffset : UInt64 := 936
abbrev noReleasedOffset : UInt64 := 944
abbrev recordSize : UInt64 := 952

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
  let seed ← stackAlloc 32
  openingSeed ix.ptr yesKey noKey seed
  createMarket record yesWallet system program seed deposit
  CPI.systemTransfer system yesWallet record yesDebit
  CPI.systemTransfer system noWallet record noDebit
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

@[noinline] def finalize (record : AccountView) (program : Ptr) : SolanaM Unit := do
  PublicMarket.writableOwned record program recordSize
  requireLive record
  let now ← getClockSlot
  let status ← AuraChallengeMarket.closeStatus (AccountView.dataPtr record) now
  AccountView.writeDataU64 record DirectRange.finalSlotOffset now
  AccountView.writeDataU64 record 0 status

@[inline] def releasedOffset (side : UInt64) : UInt64 :=
  if side == 0 then yesReleasedOffset else noReleasedOffset

@[inline] def recipientOffset (side : UInt64) : UInt64 :=
  if side == 0 then DirectRange.yesWalletOffset else DirectRange.noWalletOffset

@[noinline] def payOnce (record wallet : AccountView) (marker amount : UInt64) : SolanaM Unit := do
  let taken ← AccountView.readDataU64 record marker
  SolanaM.require (taken == 0) Err.invalidAccountData
  SettlementReserve.pay record wallet amount
  AccountView.writeDataU64 record marker 1

@[inline] def credit (status side yesStake noStake pot : UInt64) : UInt64 :=
  let (yesAmount, noAmount) := AuraChallengeMarket.credits status yesStake noStake pot
  if side == 0 then yesAmount else noAmount

@[noinline] def payment (status side yesStake noStake reserve : UInt64) : SolanaM UInt64 := do
  let pot ← checkedAdd64 yesStake noStake
  checkedAdd64 (credit status side yesStake noStake pot) reserve

@[noinline] def release (record wallet : AccountView) (program : Ptr) (side : UInt64) : SolanaM Unit := do
  PublicMarket.writableOwned record program recordSize
  requireVersion record
  SolanaM.require (side < 2) Err.invalidInstructionData
  let status ← AccountView.readDataU64 record 0
  SolanaM.require (DirectRange.paidYes <= status && status <= AuraChallengeMarket.refundedDispute)
    Err.invalidAccountData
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

end Foundra.AuraIndependentMarket
