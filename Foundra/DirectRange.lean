import Foundra.RangeMarket

set_option warningAsError true

open LeanSVM

namespace Foundra.DirectRange

abbrev recordSize : UInt64 := 216
abbrev live : UInt64 := 1
abbrev paidYes : UInt64 := 2
abbrev paidNo : UInt64 := 3
abbrev refundedInconclusive : UInt64 := 4
abbrev refundedExpired : UInt64 := 5

abbrev acceptByOffset : UInt64 := 8
abbrev cutoffOffset : UInt64 := 16
abbrev resolveByOffset : UInt64 := 24
abbrev yesStakeOffset : UInt64 := 32
abbrev noStakeOffset : UInt64 := 40
abbrev finalSlotOffset : UInt64 := 48
abbrev yesWalletOffset : UInt64 := 56
abbrev noWalletOffset : UInt64 := 88
abbrev ruleDigestOffset : UInt64 := 120
abbrev challengeDigestOffset : UInt64 := 152
abbrev anchorOffset : UInt64 := 184

@[inline] def payoutPlan (decision yesStake noStake pot : UInt64) : UInt64 × UInt64 × UInt64 :=
  if decision == IntervalEvidence.yes then (paidYes, pot, 0)
  else if decision == IntervalEvidence.no then (paidNo, 0, pot)
  else (refundedInconclusive, yesStake, noStake)

theorem decisiveYesPaysPot (yesStake noStake pot : UInt64) :
    payoutPlan IntervalEvidence.yes yesStake noStake pot = (paidYes, pot, 0) := by
  simp [payoutPlan]

theorem decisiveNoPaysPot (yesStake noStake pot : UInt64) :
    payoutPlan IntervalEvidence.no yesStake noStake pot = (paidNo, 0, pot) := by
  simp [payoutPlan, show IntervalEvidence.no ≠ IntervalEvidence.yes by decide]

theorem straddledStrikeReturnsOriginalStakes {lower upper strike : UInt64}
    (lo : lower ≤ strike) (hi : strike < upper) (yesStake noStake pot : UInt64) :
    payoutPlan (IntervalEvidence.decideStrike lower upper strike) yesStake noStake pot =
      (refundedInconclusive, yesStake, noStake) := by
  rw [IntervalEvidence.straddledStrikeIsInconclusive lo hi]
  simp [payoutPlan, show IntervalEvidence.inconclusive ≠ IntervalEvidence.yes by decide,
    show IntervalEvidence.inconclusive ≠ IntervalEvidence.no by decide]

theorem payoutConservesStakes (decision yesStake noStake pot : UInt64)
    (total : pot.toNat = yesStake.toNat + noStake.toNat) :
    let (_, yesAmount, noAmount) := payoutPlan decision yesStake noStake pot
    yesAmount.toNat + noAmount.toNat = yesStake.toNat + noStake.toNat := by
  by_cases hYes : decision = IntervalEvidence.yes
  · simp [payoutPlan, hYes, total]
  · by_cases hNo : decision = IntervalEvidence.no
    · subst decision
      rw [decisiveNoPaysPot]
      simpa using total
    · simp [payoutPlan, hYes, hNo]

@[inline] def requireWallets (record yesWallet noWallet : AccountView) : SolanaM Unit := do
  let data := AccountView.dataPtr record
  AccountView.requireNonDup yesWallet
  AccountView.requireNonDup noWallet
  AccountView.requireWritable yesWallet
  AccountView.requireWritable noWallet
  requireKeyEq (AccountView.keyPtr yesWallet) (data + yesWalletOffset) Err.invalidArgument
  requireKeyEq (AccountView.keyPtr noWallet) (data + noWalletOffset) Err.invalidArgument

@[inline] def requireUnusedReceipt (receipt : AccountView) (key : Ptr) : SolanaM Unit := do
  AccountView.requireNonDup receipt
  requireKeyEq (AccountView.keyPtr receipt) key Err.invalidInstructionData
  let length ← AccountView.dataLen receipt
  SolanaM.require (length == 0) Err.accountAlreadyInitialized

@[noinline] def openFunded (record yesWallet noWallet system first second third : AccountView)
    (ix : LeanSVM.ByteSlice) (program : Ptr) : SolanaM Unit := do
  PublicMarket.writableOwned record program recordSize
  PublicMarket.requireNew record
  AccountView.requireNonDup yesWallet
  AccountView.requireNonDup noWallet
  AccountView.requireWritable yesWallet
  AccountView.requireWritable noWallet
  AccountView.requireSigner yesWallet
  AccountView.requireSigner noWallet
  AccountView.requireNonDup system
  CPI.checkSystemProg system
  let acceptBy ← loadU64 ix.ptr 8
  let cutoff ← loadU64 ix.ptr 16
  let resolveBy ← loadU64 ix.ptr 24
  let yesStake ← loadU64 ix.ptr 32
  let noStake ← loadU64 ix.ptr 40
  let now ← getClockSlot
  SolanaM.require (now < acceptBy && acceptBy <= cutoff && cutoff < resolveBy) PositionTrading.outsideTradingWindow
  SolanaM.require (yesStake > 0 && noStake > 0) Err.invalidArgument
  let _ ← checkedAdd64 yesStake noStake
  let rule := ix.ptr + 48
  ForecastMarket.requireDigest rule
  ForecastMarket.requireDigest (rule + 32)
  RangeMarket.requireDistinctSources rule
  requireUnusedReceipt first (rule + 104)
  requireUnusedReceipt second (rule + 168)
  requireUnusedReceipt third (rule + 232)
  let yesKey := AccountView.keyPtr yesWallet
  let noKey := AccountView.keyPtr noWallet
  requireKeyNe (rule + 72) yesKey Err.invalidInstructionData
  requireKeyNe (rule + 136) yesKey Err.invalidInstructionData
  requireKeyNe (rule + 200) yesKey Err.invalidInstructionData
  requireKeyNe (rule + 72) noKey Err.invalidInstructionData
  requireKeyNe (rule + 136) noKey Err.invalidInstructionData
  requireKeyNe (rule + 200) noKey Err.invalidInstructionData
  let data := AccountView.dataPtr record
  RangeMarket.hashRule rule (data + ruleDigestOffset)
  PublicMarket.hashRecord ix program (AccountView.keyPtr record) yesKey noKey (data + challengeDigestOffset)
  pubkeyCopy (data + anchorOffset) rule
  pubkeyCopy (data + yesWalletOffset) yesKey
  pubkeyCopy (data + noWalletOffset) noKey
  AccountView.writeDataU64 record acceptByOffset acceptBy
  AccountView.writeDataU64 record cutoffOffset cutoff
  AccountView.writeDataU64 record resolveByOffset resolveBy
  AccountView.writeDataU64 record yesStakeOffset yesStake
  AccountView.writeDataU64 record noStakeOffset noStake
  CPI.systemTransfer system yesWallet record yesStake
  CPI.systemTransfer system noWallet record noStake
  AccountView.writeDataU64 record 0 live

@[noinline] def authenticateReports (record first second third : AccountView) (ix : LeanSVM.ByteSlice) : SolanaM UInt64 := do
  let data := AccountView.dataPtr record
  let rule := ix.ptr + 8
  let commitment ← stackAlloc 32
  RangeMarket.hashRule rule commitment
  requireKeyEq commitment (data + ruleDigestOffset) Err.invalidInstructionData
  let anchor := data + anchorOffset
  let observation := rule + 32
  let bounds := rule + RangeMarket.ruleSize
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
  return decision

@[inline] def finish (record yesWallet noWallet : AccountView) (status yesAmount noAmount now : UInt64) : SolanaM Unit := do
  if yesAmount > 0 then SettlementReserve.pay record yesWallet yesAmount
  if noAmount > 0 then SettlementReserve.pay record noWallet noAmount
  AccountView.writeDataU64 record finalSlotOffset now
  AccountView.writeDataU64 record 0 status

@[noinline] def settleFunded (record first second third yesWallet noWallet : AccountView) (ix : LeanSVM.ByteSlice)
    (program : Ptr) : SolanaM Unit := do
  PublicMarket.writableOwned record program recordSize
  PublicMarket.requireStatus record live
  requireWallets record yesWallet noWallet
  let now ← getClockSlot
  let cutoff ← AccountView.readDataU64 record cutoffOffset
  let resolveBy ← AccountView.readDataU64 record resolveByOffset
  SolanaM.require (cutoff <= now && now < resolveBy) PositionTrading.outsideTradingWindow
  let decision ← authenticateReports record first second third ix
  let yesStake ← AccountView.readDataU64 record yesStakeOffset
  let noStake ← AccountView.readDataU64 record noStakeOffset
  let pot ← checkedAdd64 yesStake noStake
  let (status, yesAmount, noAmount) := payoutPlan decision yesStake noStake pot
  finish record yesWallet noWallet status yesAmount noAmount now

@[noinline] def refundExpired (record yesWallet noWallet : AccountView) (program : Ptr) : SolanaM Unit := do
  PublicMarket.writableOwned record program recordSize
  PublicMarket.requireStatus record live
  requireWallets record yesWallet noWallet
  let now ← getClockSlot
  let resolveBy ← AccountView.readDataU64 record resolveByOffset
  SolanaM.require (resolveBy <= now) PositionTrading.outsideTradingWindow
  let yesStake ← AccountView.readDataU64 record yesStakeOffset
  let noStake ← AccountView.readDataU64 record noStakeOffset
  finish record yesWallet noWallet refundedExpired yesStake noStake now

def entrypoint (input : Ptr) : SolanaM Unit := do
  let count ← Input.numAccounts input
  if count == 7 then
    let (record, yesWallet, noWallet, system, first, second, third, ix, program) ← Input.parse7 input
    SolanaM.require (ix.len == 312) Err.invalidInstructionData
    let op ← loadU64 ix.ptr 0
    SolanaM.require (op == 1) Err.invalidInstructionData
    openFunded record yesWallet noWallet system first second third ix program
  else if count == 6 then
    let (record, first, second, third, yesWallet, noWallet, ix, program) ← Input.parse6 input
    SolanaM.require (ix.len == 320) Err.invalidInstructionData
    let op ← loadU64 ix.ptr 0
    SolanaM.require (op == 2) Err.invalidInstructionData
    settleFunded record first second third yesWallet noWallet ix program
  else
    SolanaM.require (count == 3) Err.invalidArgument
    let (record, yesWallet, noWallet, ix, program) ← Input.parse3 input
    SolanaM.require (ix.len == 8) Err.invalidInstructionData
    let op ← loadU64 ix.ptr 0
    SolanaM.require (op == 3) Err.invalidInstructionData
    refundExpired record yesWallet noWallet program

end Foundra.DirectRange
