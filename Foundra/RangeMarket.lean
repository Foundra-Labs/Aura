import Foundra.IntervalEvidence
import Foundra.PublicMarket
import Foundra.RangeKeeperReserve

set_option warningAsError true

open LeanSVM

namespace Foundra.RangeMarket

abbrev ruleSize : UInt64 := 264
abbrev reasonOffset : UInt64 := 96
abbrev inconclusiveEvidence : UInt64 := 1
abbrev settlementExpired : UInt64 := 2

-- The new program reuses escrow layout. These two fields commit to the receipt root and exact rule bytes.
abbrev anchorOffset := PublicMarket.verifierOffset
abbrev ruleDigestOffset := PublicMarket.evidenceOffset

@[inline] def hashRule (rule output : Ptr) : SolanaM Unit := do
  let descriptor ← stackAlloc 16
  storeU64 descriptor 0 rule
  storeU64 descriptor 8 ruleSize
  let result ← sha256 descriptor 1 output
  SolanaM.require (result == 0) Err.invalidArgument

@[noinline] def requireDistinctSources (rule : Ptr) : SolanaM Unit := do
  let a := rule + 72
  let b := rule + 136
  let c := rule + 200
  requireKeyNe a b Err.invalidInstructionData
  requireKeyNe a c Err.invalidInstructionData
  requireKeyNe b c Err.invalidInstructionData
  requireKeyNe (a + 32) (b + 32) Err.invalidInstructionData
  requireKeyNe (a + 32) (c + 32) Err.invalidInstructionData
  requireKeyNe (b + 32) (c + 32) Err.invalidInstructionData

@[noinline] def openRange (market maker : AccountView) (ix : LeanSVM.ByteSlice) (program : Ptr) : SolanaM Unit := do
  PublicMarket.requireOpenTerms market maker ix program
  let rule := ix.ptr + 48
  ForecastMarket.requireDigest rule
  ForecastMarket.requireDigest (rule + 32)
  requireDistinctSources rule
  let data := AccountView.dataPtr market
  let commitment := data + ruleDigestOffset
  hashRule rule commitment
  PublicMarket.hashRecord ix program (AccountView.keyPtr market) (AccountView.keyPtr maker)
    commitment (data + PublicMarket.marketDigestOffset)
  pubkeyCopy (data + anchorOffset) rule
  PublicMarket.writeOpenTerms market maker ix

@[inline] def settlementState (decision : UInt64) : UInt64 × UInt64 × UInt64 :=
  if decision == IntervalEvidence.yes then (PublicMarket.counting, HeadToHead.resolvedYes, 0)
  else if decision == IntervalEvidence.no then (PublicMarket.counting, HeadToHead.resolvedNo, 0)
  else (PublicMarket.voided, 0, inconclusiveEvidence)

theorem straddledStrikeRefunds {lower upper strike : UInt64} (lo : lower ≤ strike) (hi : strike < upper) :
    settlementState (IntervalEvidence.decideStrike lower upper strike) = (PublicMarket.voided, 0, inconclusiveEvidence) := by
  rw [IntervalEvidence.straddledStrikeIsInconclusive lo hi]
  decide

theorem decisiveYesSettles :
    settlementState IntervalEvidence.yes = (PublicMarket.counting, HeadToHead.resolvedYes, 0) := by decide

theorem decisiveNoSettles :
    settlementState IntervalEvidence.no = (PublicMarket.counting, HeadToHead.resolvedNo, 0) := by decide

@[noinline] def settleRange (market first second third : AccountView) (ix : LeanSVM.ByteSlice) (program : Ptr) :
    SolanaM Unit := do
  SolanaM.require (ix.len == 320) Err.invalidInstructionData
  PublicMarket.requireLiveRegisteredMarket market program
  let _ ← PublicMarket.requireSettlementWindow market
  let data := AccountView.dataPtr market
  let rule := ix.ptr + 8
  let commitment ← stackAlloc 32
  hashRule rule commitment
  requireKeyEq commitment (data + ruleDigestOffset) Err.invalidInstructionData
  let anchor := data + anchorOffset
  let observation := rule + 32
  let bounds := rule + ruleSize
  IntervalEvidence.checkReceiptBounds first anchor observation (rule + 72) bounds
  IntervalEvidence.checkReceiptBounds second anchor observation (rule + 136) (bounds + 16)
  IntervalEvidence.checkReceiptBounds third anchor observation (rule + 200) (bounds + 32)
  let strike ← loadU64 rule 64
  let al ← loadU64 bounds 0
  let au ← loadU64 bounds 8
  let bl ← loadU64 bounds 16
  let bu ← loadU64 bounds 24
  let cl ← loadU64 bounds 32
  let cu ← loadU64 bounds 40
  let (_, _, decision) ← IntervalEvidence.quote al au bl bu cl cu strike
  let (phase, result, reason) := settlementState decision
  AccountView.writeDataU64 market PublicMarket.resultOffset result
  AccountView.writeDataU64 market reasonOffset reason
  AccountView.writeDataU64 market 0 phase

@[inline] def voidRangeMarket (market : AccountView) (program : Ptr) : SolanaM Unit := do
  PublicMarket.voidExpired market program
  AccountView.writeDataU64 market reasonOffset settlementExpired

@[inline] def advanceRangeMarket (market shard : AccountView) (ix : LeanSVM.ByteSlice) (program : Ptr) : SolanaM Unit := do
  SolanaM.require (ix.len == 8 || ix.len == 16) Err.invalidInstructionData
  let expected ← if ix.len == 16 then do
    let phase ← loadU64 ix.ptr 8
    SolanaM.require (PublicMarket.counting <= phase && phase <= PublicMarket.funding) Err.invalidInstructionData
    SolanaM.pure phase
  else SolanaM.pure 0
  PublicMarket.advance market shard program expected

def entrypoint (input : Ptr) : SolanaM Unit := do
  let count ← Input.numAccounts input
  if count == 6 then
    let (market, first, second, third, reserve, keeper, ix, program) ← Input.parse6 input
    SolanaM.require (ix.len == 320) Err.invalidInstructionData
    let op ← loadU64 ix.ptr 0
    SolanaM.require (op == 10) Err.invalidInstructionData
    settleRange market first second third ix program
    RangeKeeperReserve.reward market reserve keeper program
  else if count == 5 then
    let (a, b, c, d, system, ix, program) ← Input.parse5 input
    SolanaM.require (ix.len >= 8) Err.invalidInstructionData
    let op ← loadU64 ix.ptr 0
    if op == 3 then PublicMarket.enter a b c d a system ix program false
    else if op == 5 then PublicMarket.buy a b c d a system ix program false
    else SolanaM.fail Err.invalidInstructionData
  else if count == 4 then
    let (a, b, c, d, ix, program) ← Input.parse4 input
    SolanaM.require (ix.len >= 8) Err.invalidInstructionData
    let op ← loadU64 ix.ptr 0
    if op == 6 then settleRange a b c d ix program
    else if op == 8 && ix.len == 8 then PublicMarket.claim a b c d program
    else if op == 11 then do
      advanceRangeMarket a b ix program
      RangeKeeperReserve.reward a c d program
    else if op == 13 then RangeKeeperReserve.fund a b c d ix program
    else SolanaM.fail Err.invalidInstructionData
  else if count == 3 then
    let (market, a, b, ix, program) ← Input.parse3 input
    SolanaM.require (ix.len >= 8) Err.invalidInstructionData
    let op ← loadU64 ix.ptr 0
    if op == 4 && ix.len == 32 then PublicMarket.listPosition market a b market ix program false
    else if op == 12 && ix.len == 8 then do
      voidRangeMarket market program
      RangeKeeperReserve.reward market a b program
    else if op == 14 && ix.len == 8 then RangeKeeperReserve.reclaim market a b program
    else SolanaM.fail Err.invalidInstructionData
  else if count == 2 then
    let (market, other, ix, program) ← Input.parse2 input
    SolanaM.require (ix.len >= 8) Err.invalidInstructionData
    let op ← loadU64 ix.ptr 0
    if op == 1 && ix.len == 312 then openRange market other ix program
    else if op == 2 && ix.len == 8 then PublicMarket.registerShard market other program
    else if op == 7 then advanceRangeMarket market other ix program
    else SolanaM.fail Err.invalidInstructionData
  else
    SolanaM.require (count == 1) Err.invalidArgument
    let (market, ix, program) ← Input.parse1 input
    SolanaM.require (ix.len == 8) Err.invalidInstructionData
    let op ← loadU64 ix.ptr 0
    SolanaM.require (op == 9) Err.invalidInstructionData
    voidRangeMarket market program

end Foundra.RangeMarket
