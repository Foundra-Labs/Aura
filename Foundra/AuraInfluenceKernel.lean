import Foundra.AuraCouncil

set_option warningAsError true

open LeanSVM
namespace Foundra.AuraInfluence

-- Four reserved budgets. Two bits per possible ordinary admission make
-- every quarter-share exact, even along a chain of 28 admissions.
abbrev unitWeight : UInt64 := 72057594037927936
abbrev budget : UInt64 := 288230376151711744

@[inline] def part (w : UInt64) : UInt64 := w / 4
@[inline] def stays (w : UInt64) : UInt64 := w - part w
@[inline] def granted (x y z : UInt64) : UInt64 := part x + part y + part z

@[inline] def splittable (w : UInt64) : Bool :=
  0 < w && w ≤ unitWeight && w % 4 == 0

-- Caller resolves three distinct sponsors and a new ordinary seat.
@[noinline] def split (a b c child : Ptr) : SolanaM Unit := do
  let x ← loadU64 a 0
  let y ← loadU64 b 0
  let z ← loadU64 c 0
  let prior ← loadU64 child 0
  SolanaM.require (prior == 0 && splittable x && splittable y && splittable z) Err.invalidAccountData
  storeU64 a 0 (stays x)
  storeU64 b 0 (stays y)
  storeU64 c 0 (stays z)
  storeU64 child 0 (granted x y z)

-- A missing founder, abstention or inactive seat never lowers the threshold.
@[inline] def verdict (yes no : UInt64) : UInt64 :=
  if PercolatorVote.strictMajority yes budget budget then 1
  else if PercolatorVote.strictMajority no budget budget then 2
  else 0

end Foundra.AuraInfluence
