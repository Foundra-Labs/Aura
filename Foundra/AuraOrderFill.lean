import Init.Omega
import LeanSVM.Input

set_option warningAsError true

open LeanSVM

namespace Foundra.AuraOrderFill

structure Order where
  remainingShares : Nat
  stakePerShare : Nat
  deriving DecidableEq

structure Fill where
  shares : Nat
  yesStake : Nat
  noStake : Nat
  deriving DecidableEq

/-- Both sides authorize their exact stake per share. Matching needs no price feed. -/
def matchOrders (payoutPerShare : Nat) (yes no : Order) : Option Fill :=
  let shares := min yes.remainingShares no.remainingShares
  if 0 < shares ∧ 0 < yes.stakePerShare ∧ 0 < no.stakePerShare ∧ yes.stakePerShare + no.stakePerShare = payoutPerShare
  then some ⟨shares, shares * yes.stakePerShare, shares * no.stakePerShare⟩ else none

theorem matchHonorsBothOrders {payoutPerShare : Nat} {yes no : Order} {fill : Fill}
    (matched : matchOrders payoutPerShare yes no = some fill) :
    0 < fill.shares ∧ fill.shares ≤ yes.remainingShares ∧ fill.shares ≤ no.remainingShares ∧
      fill.yesStake = fill.shares * yes.stakePerShare ∧ fill.noStake = fill.shares * no.stakePerShare ∧
      fill.yesStake + fill.noStake = fill.shares * payoutPerShare := by
  dsimp only [matchOrders] at matched
  split at matched
  · rename_i eligible
    obtain rfl := Option.some.inj matched
    refine ⟨eligible.1, Nat.min_le_left .., Nat.min_le_right .., rfl, rfl, ?_⟩
    rw [← Nat.mul_add, eligible.2.2.2]
  · contradiction

theorem matchRejectsOtherPrices {payoutPerShare : Nat} {yes no : Order}
    (mismatch : yes.stakePerShare + no.stakePerShare ≠ payoutPerShare) :
    matchOrders payoutPerShare yes no = none := by
  simp [matchOrders, mismatch]

/-- Quote the exact-price fill for the smaller remaining order, within u64 collateral limits. -/
def quoteEntrypoint (input : Ptr) : SolanaM Unit := do
  SolanaM.require ((← Input.numAccounts input) == 0) Err.invalidArgument
  let (ix, _) ← Input.parse0 input
  SolanaM.require (ix.len == 40) Err.invalidInstructionData
  let payoutPerShare ← loadU64 ix.ptr 0
  let yesRemaining ← loadU64 ix.ptr 8
  let yesPrice ← loadU64 ix.ptr 16
  let noRemaining ← loadU64 ix.ptr 24
  let noPrice ← loadU64 ix.ptr 32
  let shares := if yesRemaining <= noRemaining then yesRemaining else noRemaining
  SolanaM.require (shares > 0 && yesPrice > 0 && noPrice > 0) Err.invalidArgument
  SolanaM.require ((← checkedAdd64 yesPrice noPrice) == payoutPerShare) Err.invalidArgument
  let _ ← checkedMul64 shares payoutPerShare
  let yesStake := shares * yesPrice
  let noStake := shares * noPrice
  let result ← stackAlloc 24
  storeU64 result 0 shares
  storeU64 result 8 yesStake
  storeU64 result 16 noStake
  setReturnData result 24

example : matchOrders 1000 ⟨10, 650⟩ ⟨4, 350⟩ = some ⟨4, 2600, 1400⟩ := by decide
example : matchOrders 1000 ⟨10, 650⟩ ⟨4, 400⟩ = none := by decide
example : matchOrders 1000 ⟨0, 500⟩ ⟨4, 500⟩ = none := by decide
example : matchOrders 1000 ⟨10, 0⟩ ⟨4, 1000⟩ = none := by decide

end Foundra.AuraOrderFill
