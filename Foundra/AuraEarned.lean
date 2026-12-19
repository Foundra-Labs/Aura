import Foundra.AuraInfluence

set_option warningAsError true

open LeanSVM
namespace Foundra.AuraEarned

-- One record binds a public Council snapshot to a separate advisory proposal.
-- Each poll/circle pair has exactly one job, independent of the contributor.
abbrev issuedOffset : UInt64 := 8
abbrev yesOffset : UInt64 := 16
abbrev noOffset : UInt64 := 24
abbrev verdictOffset : UInt64 := 32
abbrev boardOffset : UInt64 := 40
abbrev proposalOffset : UInt64 := 72
abbrev jobsOffset : UInt64 := 104
abbrev jobSize : UInt64 := 56
abbrev jobCount : UInt64 := 8
abbrev snapshotOffset : UInt64 := 552
abbrev recordSize : UInt64 := 5000
abbrev reward : UInt64 := 36028797018963968
abbrev cap : UInt64 := AuraInfluence.budget

@[inline] def jobPtr (data : Ptr) (job : UInt64) : Ptr :=
  data + jobsOffset + job * jobSize

-- Compare both masks, bit by bit, directly with the 32 original ballots.
-- A bit is set exactly when the seat belongs to this circle and voted that way.
@[noinline] def checkReport (data : Ptr) (job x y count : UInt64) : SolanaM Unit := do
  if count == 0 then return ()
  else
    let index := count - 1
    let member := data + snapshotOffset + AuraCouncil.seatsOffset + index * AuraCouncil.seatSize
    let circle ← loadU64 member AuraCouncil.circle
    let choice ← loadU64 member (AuraCouncil.ballots + (job / 4) * 8)
    let here := circle == job % 4 + 1
    let a := (x >>> index) &&& 1
    let b := (y >>> index) &&& 1
    SolanaM.require (a == (if here && choice == 1 then 1 else 0) &&
      b == (if here && choice == 2 then 1 else 0)) Err.invalidInstructionData
    checkReport data job x y index
termination_by count.toNat
decreasing_by
  have positive : count.toNat ≠ 0 := by
    intro h
    have zero : count = 0 := UInt64.toNat_inj.mp (by rw [h]; rfl)
    subst count
    simp_all
  have one : (1 : UInt64).toNat = 1 := rfl
  change (count - 1).toNat < count.toNat
  rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega))]
  omega

-- Atomic credit to the first correct submitter. Zero-activity jobs stay vacant.
@[noinline] def claim (data owner : Ptr) (job x y : UInt64) : SolanaM Unit := do
  let slot := jobPtr data job
  let status ← loadU64 slot 0
  SolanaM.require (status == 0) Err.accountAlreadyInitialized
  SolanaM.require (x <= 0xffffffff && y <= 0xffffffff && (x ||| y) != 0) Err.invalidInstructionData
  checkReport data job x y AuraCouncil.seatCount
  let issued ← loadU64 data issuedOffset
  let next ← checkedAdd64 issued reward
  SolanaM.require (next <= cap) Err.invalidAccountData
  pubkeyCopy (slot + 8) owner
  storeU64 slot 40 x
  storeU64 slot 48 y
  storeU64 slot 0 1
  storeU64 data issuedOffset next

-- Each credited job can vote once. An unclaimed job still counts in the
-- denominator. Reusing the same signer never increases any job's weight.
@[noinline] def cast (data owner : Ptr) (job x y : UInt64) : SolanaM Unit := do
  let slot := jobPtr data job
  let status ← loadU64 slot 0
  SolanaM.require (status == 1) Err.invalidAccountData
  requireKeyEq (slot + 8) owner Err.invalidArgument
  SolanaM.require ((x == 1 || x == 2) && y == 0) Err.invalidInstructionData
  let issued ← loadU64 data issuedOffset
  let yes ← loadU64 data yesOffset
  let no ← loadU64 data noOffset
  let nextYes ← checkedAdd64 yes (if x == 1 then reward else 0)
  let nextNo ← checkedAdd64 no (if x == 2 then reward else 0)
  let total ← checkedAdd64 nextYes nextNo
  SolanaM.require (total <= issued && issued <= cap) Err.invalidAccountData
  storeU64 slot 0 (x + 1)
  storeU64 data yesOffset nextYes
  storeU64 data noOffset nextNo
  storeU64 data verdictOffset (AuraInfluence.verdict nextYes nextNo)

@[inline] def update (data owner : Ptr) (op job x y : UInt64) : SolanaM Unit := do
  SolanaM.require (job < jobCount) Err.invalidInstructionData
  if op == 1 then claim data owner job x y
  else
    SolanaM.require (op == 2) Err.invalidInstructionData
    cast data owner job x y

def entrypoint (input : Ptr) : SolanaM Unit := do
  let accounts ← Input.numAccounts input
  SolanaM.require (accounts == 2) Err.invalidArgument
  let (record, source, ix, program) ← Input.parse2 input
  SolanaM.require (ix.len == 64) Err.invalidInstructionData
  PercolatorVote.checkSized record program recordSize
  let data := AccountView.dataPtr record
  let stored ← loadU64 data 0
  let op ← loadU64 ix.ptr 0
  let job ← loadU64 ix.ptr 8
  let x ← loadU64 ix.ptr 16
  let y ← loadU64 ix.ptr 24
  let digest := ix.ptr + 32
  let owner := AccountView.keyPtr source
  if op == 0 then
    AccountView.requireSigner record
    SolanaM.require (stored == 0) Err.accountAlreadyInitialized
    SolanaM.require ((job ||| x ||| y) == 0) Err.invalidInstructionData
    ForecastMarket.requireDigest digest
    AuraInfluence.checkBoard source
    memset data 0 recordSize
    storeU64 data 0 1
    pubkeyCopy (data + boardOffset) owner
    pubkeyCopy (data + proposalOffset) digest
    memcpy (data + snapshotOffset) (AccountView.dataPtr source) AuraCouncil.boardSize
  else
    SolanaM.require (stored == 1) Err.invalidAccountData
    AccountView.requireNonDup source
    AccountView.requireSigner source
    requireKeyEq (data + proposalOffset) digest Err.invalidInstructionData
    update data owner op job x y

end Foundra.AuraEarned
