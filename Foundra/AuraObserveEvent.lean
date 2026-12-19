import Foundra.AuraObservePost

/-! V8. One immutable roster and nine append-only score records. The event
    account signs creation only. It has no power to select a result. -/
set_option warningAsError true
open LeanSVM
namespace Foundra.AuraObserveEvent
open DirectRange (paidYes paidNo)
open AuraChallengeMarket (refundedDispute)

-- Three groups of three. Check every pair, including pairs across groups.
@[noinline] def distinctTriple (p : Ptr) : SolanaM Unit := do
  ForecastMarket.requireDigest p
  ForecastMarket.requireDigest (p + 32)
  ForecastMarket.requireDigest (p + 64)
  requireKeyNe p (p + 32) Err.invalidInstructionData
  requireKeyNe p (p + 64) Err.invalidInstructionData
  requireKeyNe (p + 32) (p + 64) Err.invalidInstructionData

@[noinline] def separate (p q : Ptr) : SolanaM Unit := do
  AuraChallengeMarket.separateReviewer p q
  AuraChallengeMarket.separateReviewer (p + 32) q
  AuraChallengeMarket.separateReviewer (p + 64) q

@[noinline] def checkRoster (p : Ptr) : SolanaM Unit := do
  distinctTriple p
  distinctTriple (p + 96)
  distinctTriple (p + 192)
  separate p (p + 96)
  separate p (p + 192)
  separate (p + 96) (p + 192)

@[noinline] def initializeEvent (event : AccountView) (ptr program : Ptr) : SolanaM Unit := do
  PublicMarket.writableOwned event program 672
  AccountView.requireSigner event
  let data := AccountView.dataPtr event
  let current ← loadU64 data 0
  SolanaM.require (current == 0) Err.accountAlreadyInitialized
  let op ← loadU64 ptr 0
  SolanaM.require (op == 8) Err.invalidInstructionData
  ForecastMarket.requireDigest (ptr + 8)
  let cutoff ← loadU64 ptr 40
  let deadline ← loadU64 ptr 48
  let now ← getClockSlot
  SolanaM.require (now < cutoff && cutoff < deadline) PositionTrading.outsideTradingWindow
  checkRoster (ptr + 56)
  -- The event account cannot also appear as a nonduplicate signer.
  AuraChallengeMarket.separateReviewer (AccountView.keyPtr event) (ptr + 56)
  AuraChallengeMarket.separateReviewer (AccountView.keyPtr event) (ptr + 152)
  AuraChallengeMarket.separateReviewer (AccountView.keyPtr event) (ptr + 248)
  let descriptors ← stackAlloc 16
  storeU64 descriptors 0 (ptr + 56)
  storeU64 descriptors 8 288
  let digest ← stackAlloc 32
  let result ← sha256 descriptors 1 digest
  SolanaM.require (result == 0) Err.invalidArgument
  pubkeyCopy (data + 16) (ptr + 8)
  pubkeyCopy (data + 48) digest
  storeU64 data 80 cutoff
  storeU64 data 88 deadline
  memcpy (data + 96) (ptr + 56) 288
  memset (data + 384) 0 288
  storeU64 data 8 0
  storeU64 data 0 8

-- Four witnesses are sufficient only under the three-fault bound.
-- Outside that model, refuse conflicting certificates visible at seal.
@[inline] def choose (y n t : UInt64) : UInt64 :=
  if y >= 4 && n < 4 && t < 4 then paidYes
  else if n >= 4 && y < 4 && t < 4 then paidNo
  else if t >= 4 && y < 4 && n < 4 then refundedDispute
  else 0

@[inline] def point (row k : UInt64) : UInt64 := if row == k then 1 else 0

@[noinline] def votes (e : AccountView) (k : UInt64) : SolanaM UInt64 := do
  let a ← AccountView.readDataU64 e 384
  let b ← AccountView.readDataU64 e 416
  let c ← AccountView.readDataU64 e 448
  let d ← AccountView.readDataU64 e 480
  let f ← AccountView.readDataU64 e 512
  let g ← AccountView.readDataU64 e 544
  let h ← AccountView.readDataU64 e 576
  let i ← AccountView.readDataU64 e 608
  let j ← AccountView.readDataU64 e 640
  return point a k + point b k + point c k + point d k + point f k +
    point g k + point h k + point i k + point j k

@[noinline] def tally (e : AccountView) : SolanaM UInt64 := do
  let y ← votes e paidYes
  let n ← votes e paidNo
  let t ← votes e refundedDispute
  return choose y n t

-- Anyone may freeze the evidence at or after the review deadline. No
-- expiry on submission. A failed attempt cannot close the evidence window.
@[noinline] def freeze (event : AccountView) (ptr program : Ptr) : SolanaM Unit := do
  PublicMarket.writableOwned event program 672
  let op ← loadU64 ptr 0
  SolanaM.require (op == 10) Err.invalidInstructionData
  requireKeyEq (ptr + 8) (AccountView.dataPtr event + 16) Err.invalidInstructionData
  let version ← AccountView.readDataU64 event 0
  let locked ← AccountView.readDataU64 event 8
  SolanaM.require (version == 8 && locked == 0) Err.invalidAccountData
  let result ← tally event
  SolanaM.require (result != 0) Err.invalidAccountData
  let earliest ← AccountView.readDataU64 event 88
  let now ← getClockSlot
  SolanaM.require (earliest <= now) PositionTrading.outsideTradingWindow
  AccountView.writeDataU64 event 8 1

end Foundra.AuraObserveEvent
