import LeanSVM.Input

set_option warningAsError true

open LeanSVM

namespace Foundra.ForecastMarket

abbrev marketSize : UInt64 := 120
abbrev forecastSize : UInt64 := 80
abbrev openStatus : UInt64 := 1
abbrev yes : UInt64 := 2
abbrev no : UInt64 := 3
abbrev voidStatus : UInt64 := 4
abbrev wrongSlot : UInt64 := 1

abbrev closeOffset : UInt64 := 8
abbrev deadlineOffset : UInt64 := 16
abbrev oracleOffset : UInt64 := 24
abbrev termsOffset : UInt64 := 56
abbrev evidenceOffset : UInt64 := 88

@[inline] def requireForecastWindow (status now close : UInt64) : SolanaM Unit :=
  if status ≠ openStatus then SolanaM.fail Err.invalidAccountData
  else if close ≤ now then SolanaM.fail wrongSlot
  else SolanaM.pure ()

@[inline] def requireResolutionWindow (status now close deadline : UInt64) : SolanaM Unit :=
  if status ≠ openStatus then SolanaM.fail Err.invalidAccountData
  else if now < close ∨ deadline ≤ now then SolanaM.fail wrongSlot
  else SolanaM.pure ()

theorem cutoffRejectsForecast (now close : UInt64) (s : SvmState) (h : close ≤ now) :
    requireForecastWindow openStatus now close s = .err wrongSlot s := by
  simp [requireForecastWindow, h, SolanaM.fail]

theorem terminalRejectsResolution (status now close deadline : UInt64) (s : SvmState)
    (terminal : status ≠ openStatus) :
    requireResolutionWindow status now close deadline s = .err Err.invalidAccountData s := by
  simp [requireResolutionWindow, terminal, SolanaM.fail]

theorem resolutionRequiresWindow (status now close deadline : UInt64) (s next : SvmState)
    (accepted : requireResolutionWindow status now close deadline s = .ok () next) :
    status = openStatus ∧ close ≤ now ∧ now < deadline ∧ next = s := by
  by_cases closed : status ≠ openStatus
  · simp [requireResolutionWindow, closed, SolanaM.fail] at accepted
  by_cases outside : now < close ∨ deadline ≤ now
  · simp [requireResolutionWindow, closed, outside, SolanaM.fail] at accepted
  simp [requireResolutionWindow, closed, outside, SolanaM.pure] at accepted
  exact ⟨Decidable.not_not.mp closed, UInt64.not_lt.mp (fun h => outside (Or.inl h)),
    UInt64.not_le.mp (fun h => outside (Or.inr h)), accepted.symm⟩

@[inline] def requireOwnedAccount (account : AccountView) (program : Ptr) (size : UInt64) : SolanaM Unit := do
  AccountView.requireNonDup account
  requireKeyEq (AccountView.ownerPtr account) program Err.illegalOwner
  let actual ← AccountView.dataLen account
  SolanaM.require (actual == size) Err.invalidAccountData

@[inline] def requireOutcome (outcome : UInt64) : SolanaM Unit :=
  SolanaM.require (outcome == yes || outcome == no) Err.invalidInstructionData

@[inline] def requireDigest (digest : Ptr) : SolanaM Unit := do
  let a ← loadU64 digest 0
  let b ← loadU64 digest 8
  let c ← loadU64 digest 16
  let d ← loadU64 digest 24
  SolanaM.require ((a ||| b ||| c ||| d) != 0) Err.invalidInstructionData

@[inline] def marketWithOracle (market oracle : AccountView) (ix : ByteSlice) : SolanaM Unit := do
  AccountView.requireWritable market
  AccountView.requireNonDup oracle
  AccountView.requireSigner oracle
  SolanaM.require (ix.len >= 8) Err.invalidInstructionData
  let operation ← loadU64 ix.ptr 0
  let status ← AccountView.readDataU64 market 0
  let now ← getClockSlot
  let marketData := AccountView.dataPtr market
  if operation == 1 then
    SolanaM.require (ix.len == 56) Err.invalidInstructionData
    AccountView.requireSigner market
    SolanaM.require (status == 0) Err.accountAlreadyInitialized
    let close ← loadU64 ix.ptr 8
    let deadline ← loadU64 ix.ptr 16
    SolanaM.require (now < close && close < deadline) wrongSlot
    requireDigest (ix.ptr + 24)
    AccountView.writeDataU64 market closeOffset close
    AccountView.writeDataU64 market deadlineOffset deadline
    pubkeyCopy (marketData + oracleOffset) (AccountView.keyPtr oracle)
    pubkeyCopy (marketData + termsOffset) (ix.ptr + 24)
    AccountView.writeDataU64 market 0 openStatus
  else
    SolanaM.require (operation == 3 && ix.len == 48) Err.invalidInstructionData
    requireKeyEq (marketData + oracleOffset) (AccountView.keyPtr oracle) Err.incorrectProgramId
    let close ← AccountView.readDataU64 market closeOffset
    let deadline ← AccountView.readDataU64 market deadlineOffset
    requireResolutionWindow status now close deadline
    let outcome ← loadU64 ix.ptr 8
    requireOutcome outcome
    requireDigest (ix.ptr + 16)
    pubkeyCopy (marketData + evidenceOffset) (ix.ptr + 16)
    AccountView.writeDataU64 market 0 outcome

@[inline] def publishForecast (forecast market forecaster : AccountView) (ix : ByteSlice) : SolanaM Unit := do
  AccountView.requireWritable forecast
  AccountView.requireSigner forecast
  AccountView.requireNonDup forecaster
  AccountView.requireSigner forecaster
  SolanaM.require (ix.len == 16) Err.invalidInstructionData
  let operation ← loadU64 ix.ptr 0
  SolanaM.require (operation == 2) Err.invalidInstructionData
  let outcome ← loadU64 ix.ptr 8
  requireOutcome outcome
  let forecastStatus ← AccountView.readDataU64 forecast 0
  SolanaM.require (forecastStatus == 0) Err.accountAlreadyInitialized
  let marketStatus ← AccountView.readDataU64 market 0
  let close ← AccountView.readDataU64 market closeOffset
  let now ← getClockSlot
  requireForecastWindow marketStatus now close
  let data := AccountView.dataPtr forecast
  pubkeyCopy (data + 8) (AccountView.keyPtr market)
  pubkeyCopy (data + 40) (AccountView.keyPtr forecaster)
  AccountView.writeDataU64 forecast 72 outcome
  AccountView.writeDataU64 forecast 0 1

@[inline] def voidExpired (market : AccountView) (ix : ByteSlice) : SolanaM Unit := do
  AccountView.requireWritable market
  SolanaM.require (ix.len == 8) Err.invalidInstructionData
  let operation ← loadU64 ix.ptr 0
  SolanaM.require (operation == 4) Err.invalidInstructionData
  let status ← AccountView.readDataU64 market 0
  SolanaM.require (status == openStatus) Err.invalidAccountData
  let deadline ← AccountView.readDataU64 market deadlineOffset
  let now ← getClockSlot
  SolanaM.require (deadline <= now) wrongSlot
  AccountView.writeDataU64 market 0 voidStatus

def entrypoint (input : Ptr) : SolanaM Unit := do
  let count ← Input.numAccounts input
  if count == 1 then
    let (market, ix, program) ← Input.parse1 input
    requireOwnedAccount market program marketSize
    voidExpired market ix
  else if count == 2 then
    let (market, oracle, ix, program) ← Input.parse2 input
    requireOwnedAccount market program marketSize
    marketWithOracle market oracle ix
  else
    SolanaM.require (count == 3) Err.invalidArgument
    let (forecast, market, forecaster, ix, program) ← Input.parse3 input
    requireOwnedAccount market program marketSize
    requireOwnedAccount forecast program forecastSize
    publishForecast forecast market forecaster ix

end Foundra.ForecastMarket
