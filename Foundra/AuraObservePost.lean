import Foundra.AuraTruthRule
import LeanSVM.Verify.Specs

/-! V8 signed observation. Every observer has one permanent row in the
    event account. A late report is valid until permissionless sealing. -/
set_option warningAsError true
open LeanSVM
namespace Foundra.AuraObservePost

abbrev recordSize : UInt64 := 672
abbrev version : UInt64 := 8

@[inline] def keyAt (data i : Ptr) := data + 96 + i * 32
@[inline] def rowAt (data i : Ptr) := data + 384 + i * 32

@[noinline] def publish (event signer : AccountView) (ix : LeanSVM.ByteSlice)
    (program : Ptr) : SolanaM Unit := do
  PublicMarket.writableOwned event program recordSize
  AccountView.requireNonDup signer
  AccountView.requireSigner signer
  SolanaM.require (ix.len == 64) Err.invalidInstructionData
  let op ← loadU64 ix.ptr 0
  let i ← loadU64 ix.ptr 8
  SolanaM.require (op == 9 && i < 9) Err.invalidInstructionData
  let data := AccountView.dataPtr event
  let current ← loadU64 data 0
  let sealed ← loadU64 data 8
  SolanaM.require (current == version && sealed == 0) Err.invalidAccountData
  requireKeyEq (AccountView.keyPtr signer) (keyAt data i) Err.invalidArgument
  requireKeyEq (ix.ptr + 16) (data + 16) Err.invalidInstructionData
  let row := rowAt data i
  let status ← loadU64 row 0
  SolanaM.require (status == 0) Err.accountAlreadyInitialized
  let cutoff ← loadU64 data 80
  let a ← loadU64 ix.ptr 48
  let b ← loadU64 ix.ptr 56
  let now ← getClockSlot
  SolanaM.require (cutoff <= now) PositionTrading.outsideTradingWindow
  storeU64 row 8 a
  storeU64 row 16 b
  storeU64 row 24 now
  storeU64 row 0 (AuraTruthRule.decideResult 1 a b)

end Foundra.AuraObservePost
