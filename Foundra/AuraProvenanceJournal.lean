import Foundra.AuraObserveEvent

/-! V9. The journal is created atomically with its event. Both accounts
    have to sign initialization. Nine rows bind one observation wallet
    each to disjoint P-256 credentials, capture keys and earned work.
    Bytes [176,240) in each row are reserved for a single observation. -/
set_option warningAsError true
open LeanSVM
namespace Foundra.AuraProvenanceJournal

abbrev size : UInt64 := 2208
abbrev version : UInt64 := 9
@[inline] def row (p i : Ptr) := p + 48 + i * 240

@[noinline] def linked (event journal : AccountView) (program : Ptr) : SolanaM Unit := do
  ForecastMarket.requireOwnedAccount journal program size
  let data := AccountView.dataPtr journal
  let ver ← loadU64 data 0
  SolanaM.require (ver == version) Err.invalidAccountData
  requireKeyEq (data + 8) (AccountView.keyPtr event) Err.invalidAccountData

@[noinline] def ready (event journal : AccountView) (program : Ptr) : SolanaM Unit := do
  linked event journal program
  let count ← AccountView.readDataU64 journal 40
  SolanaM.require (count == 9) Err.invalidAccountData

@[noinline] def initBoth (event journal : AccountView) (ptr program : Ptr) : SolanaM Unit := do
  PublicMarket.writableOwned journal program size
  AccountView.requireSigner journal
  let data := AccountView.dataPtr journal
  let v ← loadU64 data 0
  SolanaM.require (v == 0) Err.accountAlreadyInitialized
  AuraObserveEvent.initializeEvent event ptr program
  memset data 0 size
  storeU64 data 0 version
  pubkeyCopy (data + 8) (AccountView.keyPtr event)

-- Compare x coordinates across both roles. Merely negating a point
-- changes its compression prefix, so comparing the whole point is weaker.
@[noinline] def apart (fresh old : Ptr) : SolanaM Unit := do
  requireKeyNe fresh old Err.invalidArgument
  requireKeyNe fresh (old + 40) Err.invalidArgument
  requireKeyNe (fresh + 40) old Err.invalidArgument
  requireKeyNe (fresh + 40) (old + 40) Err.invalidArgument
  requireKeyNe (fresh + 80) (old + 80) Err.invalidArgument

@[noinline] def credentials (data fresh : Ptr) : SolanaM Unit := do
  ForecastMarket.requireDigest fresh
  ForecastMarket.requireDigest (fresh + 40)
  ForecastMarket.requireDigest (fresh + 80)
  requireKeyNe fresh (fresh + 40) Err.invalidArgument
  let a ← loadU64 fresh 32
  let b ← loadU64 fresh 72
  SolanaM.require ((a == 2 || a == 3) && (b == 2 || b == 3)) Err.invalidArgument
  apart fresh (row data 0)
  apart fresh (row data 1)
  apart fresh (row data 2)
  apart fresh (row data 3)
  apart fresh (row data 4)
  apart fresh (row data 5)
  apart fresh (row data 6)
  apart fresh (row data 7)
  apart fresh (row data 8)

-- Sample bytes are compared independently of signatures, wallets, scores
-- and envelope heads. A reissued receipt cannot make an identical sample fresh.
@[noinline] def unused (sample old : Ptr) : SolanaM Unit := do
  requireKeyNe sample (old + 176) Err.invalidArgument
  requireKeyNe (sample + 64) (old + 208) Err.invalidArgument

@[noinline] def evidence (data sample : Ptr) : SolanaM Unit := do
  ForecastMarket.requireDigest sample
  ForecastMarket.requireDigest (sample + 64)
  unused sample (row data 0)
  unused sample (row data 1)
  unused sample (row data 2)
  unused sample (row data 3)
  unused sample (row data 4)
  unused sample (row data 5)
  unused sample (row data 6)
  unused sample (row data 7)
  unused sample (row data 8)

end Foundra.AuraProvenanceJournal
