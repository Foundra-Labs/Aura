import Foundra.SettlementReserve
import Foundra.OraclePool
import Foundra.PoolAllocation
import Foundra.PositionTrading

set_option warningAsError true

open LeanSVM

namespace Foundra.PublicMarket

abbrev maxShards : UInt64 := 64
abbrev marketSize : UInt64 := 232 + 32 * maxShards
abbrev shardSize : UInt64 := 80
abbrev positionSize : UInt64 := 216

abbrev live : UInt64 := 1
abbrev counting : UInt64 := 2
abbrev collecting : UInt64 := 3
abbrev funding : UInt64 := 4
abbrev ready : UInt64 := 5
abbrev voided : UInt64 := 6

abbrev openOffset : UInt64 := 8
abbrev closeOffset : UInt64 := 16
abbrev cutoffOffset : UInt64 := 24
abbrev resolveByOffset : UInt64 := 32
abbrev shardCountOffset : UInt64 := 40
abbrev registeredOffset : UInt64 := 48
abbrev cursorOffset : UInt64 := 56
abbrev totalYesOffset : UInt64 := 64
abbrev totalNoOffset : UInt64 := 72
abbrev resultOffset : UInt64 := 80
abbrev winningPrefixOffset : UInt64 := 88
abbrev marketDigestOffset : UInt64 := 104
abbrev verifierOffset : UInt64 := 136
abbrev evidenceOffset : UInt64 := 168
abbrev creatorOffset : UInt64 := 200
abbrev tableOffset : UInt64 := 232

abbrev shardIndexOffset : UInt64 := 8
abbrev shardYesOffset : UInt64 := 16
abbrev shardNoOffset : UInt64 := 24
abbrev shardPrefixOffset : UInt64 := 32
abbrev shardBudgetOffset : UInt64 := 40
abbrev shardMarketOffset : UInt64 := 48

abbrev sideOffset : UInt64 := 8
abbrev localPrefixOffset : UInt64 := 16
abbrev stakeOffset : UInt64 := 24
abbrev askOffset : UInt64 := 32
abbrev expiryOffset : UInt64 := 40
abbrev sequenceOffset : UInt64 := 48
abbrev ownerOffset : UInt64 := 56
abbrev positionMarketOffset : UInt64 := 88
abbrev positionShardOffset : UInt64 := 120
abbrev positionDigestOffset : UInt64 := 152
abbrev originOffset : UInt64 := 184

@[noinline] def hashRecord (terms : ByteSlice) (first second third fourth output : Ptr) : SolanaM Unit := do
  let descriptors ← stackAlloc 80
  storeU64 descriptors 0 terms.ptr
  storeU64 descriptors 8 terms.len
  storeU64 descriptors 16 first
  storeU64 descriptors 24 32
  storeU64 descriptors 32 second
  storeU64 descriptors 40 32
  storeU64 descriptors 48 third
  storeU64 descriptors 56 32
  storeU64 descriptors 64 fourth
  storeU64 descriptors 72 32
  let result ← sha256 descriptors 5 output
  SolanaM.require (result == 0) Err.invalidArgument

@[inline] def writableOwned (account : AccountView) (program : Ptr) (size : UInt64) : SolanaM Unit := do
  ForecastMarket.requireOwnedAccount account program size
  AccountView.requireWritable account

@[inline] def requireNew (account : AccountView) : SolanaM Unit := do
  AccountView.requireSigner account
  let status ← AccountView.readDataU64 account 0
  SolanaM.require (status == 0) Err.accountAlreadyInitialized

@[inline] def requireStatus (account : AccountView) (expected : UInt64) : SolanaM Unit := do
  let status ← AccountView.readDataU64 account 0
  SolanaM.require (status == expected) Err.invalidAccountData

@[inline] def requireBoundEvidence (market evidence : AccountView) : SolanaM Unit := do
  let data := AccountView.dataPtr market
  requireKeyEq (AccountView.keyPtr evidence) (data + evidenceOffset) Err.invalidAccountData
  let cutoff ← AccountView.readDataU64 market cutoffOffset
  OraclePool.requireEvidence evidence (data + verifierOffset) cutoff

@[inline] def requireTrading (market evidence : AccountView) (now : UInt64) (withReceipt : Bool := true) : SolanaM Unit := do
  requireStatus market live
  let opens ← AccountView.readDataU64 market openOffset
  let closes ← AccountView.readDataU64 market closeOffset
  SolanaM.require (opens <= now && now < closes) PositionTrading.outsideTradingWindow
  let count ← AccountView.readDataU64 market shardCountOffset
  let registered ← AccountView.readDataU64 market registeredOffset
  SolanaM.require (registered == count) Err.invalidAccountData
  if withReceipt then
    requireBoundEvidence market evidence
    requireStatus evidence ConditionalAction.waiting

@[inline] def tableEntry (market : AccountView) (index : UInt64) : Ptr :=
  AccountView.dataPtr market + tableOffset + index * 32

@[inline] def requireShard (market shard : AccountView) (program : Ptr) : SolanaM UInt64 := do
  ForecastMarket.requireOwnedAccount shard program shardSize
  requireStatus shard 1
  requireKeyEq (AccountView.keyPtr market) (AccountView.dataPtr shard + shardMarketOffset) Err.invalidAccountData
  let index ← AccountView.readDataU64 shard shardIndexOffset
  let count ← AccountView.readDataU64 market registeredOffset
  SolanaM.require (index < count && index < maxShards) Err.invalidAccountData
  requireKeyEq (AccountView.keyPtr shard) (tableEntry market index) Err.invalidAccountData
  return index

@[inline] def requirePosition (market position : AccountView) (program : Ptr) : SolanaM Unit := do
  writableOwned position program positionSize
  requireStatus position 1
  requireKeyEq (AccountView.keyPtr market) (AccountView.dataPtr position + positionMarketOffset) Err.invalidAccountData

@[inline] def requireOpenTerms (market maker : AccountView) (ix : ByteSlice) (program : Ptr) : SolanaM Unit := do
  writableOwned market program marketSize
  requireNew market
  AccountView.requireNonDup maker
  AccountView.requireSigner maker
  let opens ← loadU64 ix.ptr 8
  let closes ← loadU64 ix.ptr 16
  let cutoff ← loadU64 ix.ptr 24
  let resolveBy ← loadU64 ix.ptr 32
  let shards ← loadU64 ix.ptr 40
  let now ← getClockSlot
  SolanaM.require (now < opens && opens < closes && closes <= cutoff && cutoff < resolveBy)
    PositionTrading.outsideTradingWindow
  SolanaM.require (2 <= shards && shards <= maxShards) Err.invalidArgument

@[inline] def writeOpenTerms (market maker : AccountView) (ix : ByteSlice) : SolanaM Unit := do
  let opens ← loadU64 ix.ptr 8
  let closes ← loadU64 ix.ptr 16
  let cutoff ← loadU64 ix.ptr 24
  let resolveBy ← loadU64 ix.ptr 32
  let shards ← loadU64 ix.ptr 40
  pubkeyCopy (AccountView.dataPtr market + creatorOffset) (AccountView.keyPtr maker)
  AccountView.writeDataU64 market openOffset opens
  AccountView.writeDataU64 market closeOffset closes
  AccountView.writeDataU64 market cutoffOffset cutoff
  AccountView.writeDataU64 market resolveByOffset resolveBy
  AccountView.writeDataU64 market shardCountOffset shards
  AccountView.writeDataU64 market 0 live

@[noinline] def openMarket (market maker evidence : AccountView) (ix : ByteSlice) (program : Ptr) : SolanaM Unit := do
  SolanaM.require (ix.len == 80) Err.invalidInstructionData
  requireOpenTerms market maker ix program
  let cutoff ← loadU64 ix.ptr 24
  OraclePool.requireEvidence evidence (ix.ptr + 48) cutoff
  requireStatus evidence ConditionalAction.waiting
  let data := AccountView.dataPtr market
  hashRecord ix program (AccountView.keyPtr market) (AccountView.keyPtr maker)
    (AccountView.keyPtr evidence) (data + marketDigestOffset)
  pubkeyCopy (data + verifierOffset) (ix.ptr + 48)
  pubkeyCopy (data + evidenceOffset) (AccountView.keyPtr evidence)
  writeOpenTerms market maker ix

@[noinline] def registerShard (market shard : AccountView) (program : Ptr) : SolanaM Unit := do
  writableOwned market program marketSize
  writableOwned shard program shardSize
  requireStatus market live
  requireNew shard
  let now ← getClockSlot
  let closes ← AccountView.readDataU64 market closeOffset
  SolanaM.require (now < closes) PositionTrading.outsideTradingWindow
  let index ← AccountView.readDataU64 market registeredOffset
  let limit ← AccountView.readDataU64 market shardCountOffset
  SolanaM.require (index < limit && index < maxShards) Err.invalidAccountData
  pubkeyCopy (tableEntry market index) (AccountView.keyPtr shard)
  pubkeyCopy (AccountView.dataPtr shard + shardMarketOffset) (AccountView.keyPtr market)
  AccountView.writeDataU64 shard shardIndexOffset index
  AccountView.writeDataU64 shard 0 1
  AccountView.writeDataU64 market registeredOffset (index + 1)

@[inline] def sideTotalOffset (side : UInt64) : UInt64 :=
  if side == ForecastMarket.yes then shardYesOffset else shardNoOffset

@[noinline] def enter (market shard position wallet evidence system : AccountView) (ix : ByteSlice) (program : Ptr)
    (withReceipt : Bool := true) :
    SolanaM Unit := do
  SolanaM.require (ix.len == 56) Err.invalidInstructionData
  ForecastMarket.requireOwnedAccount market program marketSize
  AccountView.requireWritable shard
  let shardIndex ← requireShard market shard program
  writableOwned position program positionSize
  requireNew position
  AccountView.requireNonDup wallet
  AccountView.requireSigner wallet
  AccountView.requireWritable wallet
  AccountView.requireNonDup system
  CPI.checkSystemProg system
  let now ← getClockSlot
  requireTrading market evidence now withReceipt
  requireKeyEq (ix.ptr + 24) (AccountView.dataPtr market + marketDigestOffset) Err.invalidInstructionData
  let side ← loadU64 ix.ptr 8
  ForecastMarket.requireOutcome side
  let stake ← loadU64 ix.ptr 16
  SolanaM.require (stake > 0) Err.invalidArgument
  let positionData := AccountView.dataPtr position
  hashRecord ix program (AccountView.keyPtr market) (AccountView.keyPtr position)
    (AccountView.keyPtr wallet) (positionData + positionDigestOffset)
  let hashWord ← loadU64 (positionData + positionDigestOffset) 0
  let shardCount ← AccountView.readDataU64 market shardCountOffset
  SolanaM.require (hashWord % shardCount == shardIndex) Err.invalidAccountData
  let offset := sideTotalOffset side
  let stakeBoundary ← AccountView.readDataU64 shard offset
  let next ← checkedAdd64 stakeBoundary stake
  CPI.systemTransfer system wallet shard stake
  pubkeyCopy (positionData + ownerOffset) (AccountView.keyPtr wallet)
  pubkeyCopy (positionData + positionMarketOffset) (AccountView.keyPtr market)
  pubkeyCopy (positionData + positionShardOffset) (AccountView.keyPtr shard)
  pubkeyCopy (positionData + originOffset) (AccountView.keyPtr wallet)
  AccountView.writeDataU64 position sideOffset side
  AccountView.writeDataU64 position localPrefixOffset stakeBoundary
  AccountView.writeDataU64 position stakeOffset stake
  AccountView.writeDataU64 position 0 1
  AccountView.writeDataU64 shard offset next

@[noinline] def listPosition (market position seller evidence : AccountView) (ix : ByteSlice) (program : Ptr)
    (withReceipt : Bool := true) :
    SolanaM Unit := do
  SolanaM.require (ix.len == 32) Err.invalidInstructionData
  ForecastMarket.requireOwnedAccount market program marketSize
  requirePosition market position program
  AccountView.requireNonDup seller
  AccountView.requireSigner seller
  requireKeyEq (AccountView.keyPtr seller) (AccountView.dataPtr position + ownerOffset) Err.invalidArgument
  let now ← getClockSlot
  requireTrading market evidence now withReceipt
  let ask ← loadU64 ix.ptr 8
  let expiry ← loadU64 ix.ptr 16
  let expected ← loadU64 ix.ptr 24
  let sequence ← AccountView.readDataU64 position sequenceOffset
  let closes ← AccountView.readDataU64 market closeOffset
  SolanaM.require (expected == sequence) Err.invalidInstructionData
  SolanaM.require ((ask == 0 && expiry == 0) || (ask > 0 && now < expiry && expiry <= closes))
    PositionTrading.outsideTradingWindow
  let next ← checkedAdd64 sequence 1
  AccountView.writeDataU64 position sequenceOffset next
  AccountView.writeDataU64 position askOffset ask
  AccountView.writeDataU64 position expiryOffset expiry

@[noinline] def buy (market position buyer seller evidence system : AccountView) (ix : ByteSlice) (program : Ptr)
    (withReceipt : Bool := true) :
    SolanaM Unit := do
  SolanaM.require (ix.len == 24) Err.invalidInstructionData
  ForecastMarket.requireOwnedAccount market program marketSize
  requirePosition market position program
  AccountView.requireNonDup buyer
  AccountView.requireNonDup seller
  AccountView.requireSigner buyer
  AccountView.requireWritable buyer
  AccountView.requireWritable seller
  AccountView.requireNonDup system
  CPI.checkSystemProg system
  let data := AccountView.dataPtr position
  requireKeyEq (AccountView.keyPtr seller) (data + ownerOffset) Err.invalidArgument
  let now ← getClockSlot
  requireTrading market evidence now withReceipt
  let opens ← AccountView.readDataU64 market openOffset
  let closes ← AccountView.readDataU64 market closeOffset
  let expiry ← AccountView.readDataU64 position expiryOffset
  let sequence ← AccountView.readDataU64 position sequenceOffset
  let ask ← AccountView.readDataU64 position askOffset
  let quotedSequence ← loadU64 ix.ptr 8
  let quotedPrice ← loadU64 ix.ptr 16
  PositionTrading.requireFill opens closes expiry now sequence quotedSequence ask quotedPrice
  let next ← checkedAdd64 sequence 1
  CPI.systemTransfer system buyer seller ask
  pubkeyCopy (data + ownerOffset) (AccountView.keyPtr buyer)
  AccountView.writeDataU64 position sequenceOffset next
  AccountView.writeDataU64 position askOffset 0
  AccountView.writeDataU64 position expiryOffset 0

@[inline] def requireLiveRegisteredMarket (market : AccountView) (program : Ptr) : SolanaM Unit := do
  writableOwned market program marketSize
  requireStatus market live
  let registered ← AccountView.readDataU64 market registeredOffset
  let count ← AccountView.readDataU64 market shardCountOffset
  SolanaM.require (registered == count) Err.invalidAccountData

@[inline] def requireSettlementWindow (market : AccountView) : SolanaM UInt64 := do
  let cutoff ← AccountView.readDataU64 market cutoffOffset
  let resolveBy ← AccountView.readDataU64 market resolveByOffset
  let now ← getClockSlot
  HeadToHead.requireSettlement HeadToHead.accepted now cutoff resolveBy
  return cutoff

@[noinline] def begin (market evidence : AccountView) (program : Ptr) : SolanaM Unit := do
  requireLiveRegisteredMarket market program
  requireBoundEvidence market evidence
  let cutoff ← requireSettlementWindow market
  let status ← AccountView.readDataU64 evidence 0
  let decision ← AccountView.readDataU64 evidence ConditionalAction.decisionSlotOffset
  let result ← HeadToHead.resultFromReceipt status decision cutoff
  AccountView.writeDataU64 market resultOffset result
  AccountView.writeDataU64 market 0 counting

@[inline] def totals (shard : AccountView) : SolanaM (UInt64 × UInt64) := do
  let yes ← AccountView.readDataU64 shard shardYesOffset
  let no ← AccountView.readDataU64 shard shardNoOffset
  return (yes, no)

@[inline] def finalTotals (market : AccountView) : SolanaM (UInt64 × UInt64) := do
  let yes ← AccountView.readDataU64 market totalYesOffset
  let no ← AccountView.readDataU64 market totalNoOffset
  let result ← AccountView.readDataU64 market resultOffset
  let pot ← checkedAdd64 yes no
  return (pot, if result == HeadToHead.resolvedYes then yes else no)

@[inline] def requireAdvancePhase (expected actual : UInt64) : SolanaM Unit :=
  if expected = 0 ∨ expected = actual then SolanaM.pure ()
  else SolanaM.fail Err.invalidInstructionData

theorem staleAdvancePhaseRejected (expected actual : UInt64) (state : SvmState)
    (specified : expected ≠ 0) (stale : expected ≠ actual) :
    requireAdvancePhase expected actual state = .err Err.invalidInstructionData state := by
  simp [requireAdvancePhase, SolanaM.fail, specified, stale]

@[noinline] def advance (market shard : AccountView) (program : Ptr) (expectedPhase : UInt64 := 0) : SolanaM Unit := do
  writableOwned market program marketSize
  let index ← requireShard market shard program
  let cursor ← AccountView.readDataU64 market cursorOffset
  let count ← AccountView.readDataU64 market shardCountOffset
  SolanaM.require (index == cursor && cursor < count) Err.invalidAccountData
  let phase ← AccountView.readDataU64 market 0
  requireAdvancePhase expectedPhase phase
  let last := cursor + 1 == count
  let (yes, no) ← totals shard
  if phase == counting then
    let globalYes ← AccountView.readDataU64 market totalYesOffset
    let globalNo ← AccountView.readDataU64 market totalNoOffset
    let nextYes ← checkedAdd64 globalYes yes
    let nextNo ← checkedAdd64 globalNo no
    let _ ← checkedAdd64 nextYes nextNo
    AccountView.writeDataU64 market totalYesOffset nextYes
    AccountView.writeDataU64 market totalNoOffset nextNo
    if last then
      AccountView.writeDataU64 market 0 (if nextYes == 0 || nextNo == 0 then voided else collecting)
  else if phase == collecting then
    AccountView.requireWritable shard
    let balance ← checkedAdd64 yes no
    SettlementReserve.pay shard market balance
    if last then AccountView.writeDataU64 market 0 funding
  else if phase == funding then
    AccountView.requireWritable shard
    let result ← AccountView.readDataU64 market resultOffset
    let stakeBoundary ← AccountView.readDataU64 market winningPrefixOffset
    let next ← checkedAdd64 stakeBoundary (if result == HeadToHead.resolvedYes then yes else no)
    let (pot, winning) ← finalTotals market
    let budget ← PoolAllocation.quote pot winning stakeBoundary next
    SettlementReserve.pay market shard budget
    AccountView.writeDataU64 shard shardPrefixOffset stakeBoundary
    AccountView.writeDataU64 shard shardBudgetOffset budget
    AccountView.writeDataU64 market winningPrefixOffset next
    if last then
      SolanaM.require (next == winning) Err.invalidAccountData
      AccountView.writeDataU64 market 0 ready
  else
    SolanaM.fail Err.invalidAccountData
  AccountView.writeDataU64 market cursorOffset (if last then 0 else cursor + 1)

@[noinline] def claim (market shard position recipient : AccountView) (program : Ptr) : SolanaM Unit := do
  ForecastMarket.requireOwnedAccount market program marketSize
  let _ ← requireShard market shard program
  AccountView.requireWritable shard
  requirePosition market position program
  AccountView.requireNonDup recipient
  AccountView.requireWritable recipient
  let data := AccountView.dataPtr position
  requireKeyEq (AccountView.keyPtr shard) (data + positionShardOffset) Err.invalidAccountData
  requireKeyEq (AccountView.keyPtr recipient) (data + ownerOffset) Err.invalidArgument
  let phase ← AccountView.readDataU64 market 0
  SolanaM.require (phase == ready || phase == voided) Err.invalidAccountData
  let stake ← AccountView.readDataU64 position stakeOffset
  let payout ← if phase == voided then SolanaM.pure stake else do
    let result ← AccountView.readDataU64 market resultOffset
    let side ← AccountView.readDataU64 position sideOffset
    if (result == HeadToHead.resolvedYes && side == ForecastMarket.yes) ||
        (result == HeadToHead.resolvedNo && side == ForecastMarket.no) then
      let stakeBoundary ← AccountView.readDataU64 shard shardPrefixOffset
      let localStart ← AccountView.readDataU64 position localPrefixOffset
      let start ← checkedAdd64 stakeBoundary localStart
      let stop ← checkedAdd64 start stake
      let (pot, winning) ← finalTotals market
      let due ← PoolAllocation.quote pot winning start stop
      let remaining ← AccountView.readDataU64 shard shardBudgetOffset
      let next ← checkedSub64 remaining due Err.insufficientFunds
      AccountView.writeDataU64 shard shardBudgetOffset next
      SolanaM.pure due
    else
      SolanaM.pure 0
  SettlementReserve.pay shard recipient payout
  AccountView.writeDataU64 position 0 2

@[inline] def voidExpired (market : AccountView) (program : Ptr) : SolanaM Unit := do
  writableOwned market program marketSize
  requireStatus market live
  let deadline ← AccountView.readDataU64 market resolveByOffset
  let now ← getClockSlot
  SolanaM.require (deadline <= now) PositionTrading.outsideTradingWindow
  AccountView.writeDataU64 market 0 voided

def entrypoint (input : Ptr) : SolanaM Unit := do
  let count ← Input.numAccounts input
  if count == 6 then
    let (a, b, c, d, e, f, ix, program) ← Input.parse6 input
    SolanaM.require (ix.len >= 8) Err.invalidInstructionData
    let op ← loadU64 ix.ptr 0
    if op == 3 then enter a b c d e f ix program
    else if op == 5 then buy a b c d e f ix program
    else SolanaM.fail Err.invalidInstructionData
  else if count == 4 then
    let (a, b, c, d, ix, program) ← Input.parse4 input
    SolanaM.require (ix.len >= 8) Err.invalidInstructionData
    let op ← loadU64 ix.ptr 0
    if op == 4 then listPosition a b c d ix program
    else if op == 8 && ix.len == 8 then claim a b c d program
    else SolanaM.fail Err.invalidInstructionData
  else if count == 3 then
    let (market, maker, evidence, ix, program) ← Input.parse3 input
    SolanaM.require (ix.len == 80) Err.invalidInstructionData
    let op ← loadU64 ix.ptr 0
    SolanaM.require (op == 1) Err.invalidInstructionData
    openMarket market maker evidence ix program
  else if count == 2 then
    let (market, other, ix, program) ← Input.parse2 input
    SolanaM.require (ix.len == 8) Err.invalidInstructionData
    let op ← loadU64 ix.ptr 0
    if op == 2 then registerShard market other program
    else if op == 6 then begin market other program
    else if op == 7 then advance market other program
    else SolanaM.fail Err.invalidInstructionData
  else
    SolanaM.require (count == 1) Err.invalidArgument
    let (market, ix, program) ← Input.parse1 input
    SolanaM.require (ix.len == 8) Err.invalidInstructionData
    let op ← loadU64 ix.ptr 0
    SolanaM.require (op == 9) Err.invalidInstructionData
    voidExpired market program

end Foundra.PublicMarket
