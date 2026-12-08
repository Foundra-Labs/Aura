import Foundra.PublicMarket
import LeanSVM.Verify.Specs

set_option warningAsError true

open LeanSVM LeanSVM.Verify

namespace Foundra.RangeKeeperReserve

abbrev reserveSize : UInt64 := 88
abbrev funded : UInt64 := 1
abbrev retired : UInt64 := 2
abbrev feeOffset : UInt64 := 8
abbrev remainingOffset : UInt64 := 16
abbrev marketOffset : UInt64 := 24
abbrev sponsorOffset : UInt64 := 56

@[inline] def rewardBalance (remaining fee : UInt64) : SolanaM UInt64 :=
  if fee = 0 then SolanaM.fail Err.invalidArgument
  else checkedSub64 remaining fee Err.insufficientFunds

theorem paidRewardConsumesExactBudget (remaining fee after : UInt64) (state next : SvmState)
    (rewarded : rewardBalance remaining fee state = .ok after next) :
    0 < fee.toNat ∧ after.toNat + fee.toNat = remaining.toNat ∧ next = state := by
  unfold rewardBalance at rewarded
  split at rewarded
  · simp [SolanaM.fail] at rewarded
  · rename_i nonzero
    obtain ⟨within, _, balance, same⟩ :=
      (checkedSub64_ok_iff remaining fee Err.insufficientFunds after state next).mp rewarded
    have positive : 0 < fee.toNat := Nat.pos_of_ne_zero (fun zero =>
      nonzero (UInt64.toNat_inj.mp (by simpa using zero)))
    exact ⟨positive, by omega, same⟩

@[inline] def requireReserve (market reserve : AccountView) (program : Ptr) : SolanaM Unit := do
  ForecastMarket.requireOwnedAccount market program PublicMarket.marketSize
  PublicMarket.writableOwned reserve program reserveSize
  PublicMarket.requireStatus reserve funded
  requireKeyEq (AccountView.keyPtr market) (AccountView.dataPtr reserve + marketOffset) Err.invalidAccountData

@[noinline] def fund (market reserve sponsor system : AccountView) (ix : LeanSVM.ByteSlice) (program : Ptr) :
    SolanaM Unit := do
  SolanaM.require (ix.len == 24) Err.invalidInstructionData
  ForecastMarket.requireOwnedAccount market program PublicMarket.marketSize
  PublicMarket.requireStatus market PublicMarket.live
  PublicMarket.writableOwned reserve program reserveSize
  PublicMarket.requireNew reserve
  AccountView.requireNonDup sponsor
  AccountView.requireSigner sponsor
  AccountView.requireWritable sponsor
  AccountView.requireNonDup system
  CPI.checkSystemProg system
  let fee ← loadU64 ix.ptr 8
  let budget ← loadU64 ix.ptr 16
  SolanaM.require (fee > 0 && fee <= budget) Err.invalidArgument
  CPI.systemTransfer system sponsor reserve budget
  let data := AccountView.dataPtr reserve
  pubkeyCopy (data + marketOffset) (AccountView.keyPtr market)
  pubkeyCopy (data + sponsorOffset) (AccountView.keyPtr sponsor)
  AccountView.writeDataU64 reserve feeOffset fee
  AccountView.writeDataU64 reserve remainingOffset budget
  AccountView.writeDataU64 reserve 0 funded

@[noinline] def reward (market reserve keeper : AccountView) (program : Ptr) : SolanaM Unit := do
  requireReserve market reserve program
  AccountView.requireNonDup keeper
  AccountView.requireSigner keeper
  AccountView.requireWritable keeper
  let fee ← AccountView.readDataU64 reserve feeOffset
  let remaining ← AccountView.readDataU64 reserve remainingOffset
  let after ← rewardBalance remaining fee
  SettlementReserve.pay reserve keeper fee
  AccountView.writeDataU64 reserve remainingOffset after

@[noinline] def reclaim (market reserve sponsor : AccountView) (program : Ptr) : SolanaM Unit := do
  requireReserve market reserve program
  AccountView.requireNonDup sponsor
  AccountView.requireSigner sponsor
  AccountView.requireWritable sponsor
  requireKeyEq (AccountView.keyPtr sponsor) (AccountView.dataPtr reserve + sponsorOffset) Err.invalidArgument
  let phase ← AccountView.readDataU64 market 0
  SolanaM.require (phase == PublicMarket.ready || phase == PublicMarket.voided) Err.invalidAccountData
  let balance ← AccountView.lamports reserve
  AccountView.writeDataU64 reserve remainingOffset 0
  AccountView.writeDataU64 reserve 0 retired
  SettlementReserve.pay reserve sponsor balance

end Foundra.RangeKeeperReserve
