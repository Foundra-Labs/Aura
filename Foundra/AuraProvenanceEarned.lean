import Foundra.AuraEarned

/-! Admission uses prior, nonempty Council recounts as a threshold.
    An observer's advisory vote choice never enters the market. -/
set_option warningAsError true
open LeanSVM
namespace Foundra.AuraProvenanceEarned

-- Pinned local research deployment of AuraEarned
-- FixSiDfTxvoy5Zgjp5KdFU8U23ChwCxPWY3WTkmMW2fU.
@[noinline] def header (earned : AccountView) : SolanaM Unit := do
  AccountView.requireNonDup earned
  let owner := AccountView.ownerPtr earned
  let a ← loadU64 owner 0
  let b ← loadU64 owner 8
  let c ← loadU64 owner 16
  let d ← loadU64 owner 24
  SolanaM.require (a == 0x83d259a1bc1ec3da && b == 0xcda17f0dd91f34f8 &&
    c == 0x797f65abcc5ebf95 && d == 0xe3fb6ae5672e6652) Err.illegalOwner
  let len ← AccountView.dataLen earned
  let data := AccountView.dataPtr earned
  let version ← loadU64 data 0
  SolanaM.require (len == AuraEarned.recordSize && version == 1) Err.invalidAccountData
  ForecastMarket.requireDigest (data + AuraEarned.boardOffset)
  ForecastMarket.requireDigest (data + AuraEarned.proposalOffset)

@[noinline] def job (data wallet index : Ptr) : SolanaM Unit := do
  let row := AuraEarned.jobPtr data index
  let status ← loadU64 row 0
  let x ← loadU64 row 40
  let y ← loadU64 row 48
  SolanaM.require (1 <= status && status <= 3 && x <= 0xffffffff && y <= 0xffffffff &&
    (x ||| y) != 0) Err.invalidAccountData
  requireKeyEq (row + 8) wallet Err.invalidArgument

@[noinline] def check (earned : AccountView) (wallet : Ptr) (seat : UInt64) : SolanaM Unit := do
  SolanaM.require (seat < 9) Err.invalidInstructionData
  header earned
  let data := AccountView.dataPtr earned
  let circle := seat % 3
  job data wallet circle
  job data wallet (circle + 4)

end Foundra.AuraProvenanceEarned
