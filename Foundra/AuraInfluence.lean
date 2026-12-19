import Foundra.AuraInfluenceKernel

set_option warningAsError true

open LeanSVM

namespace Foundra.AuraInfluence

-- One local advisory account follows one Council board, one update at a time.
-- All offsets are bytes and integer fields are little-endian u64s.
abbrev boardKeyOffset : UInt64 := 8
abbrev sequenceOffset : UInt64 := 40
abbrev weightsOffset : UInt64 := 48
abbrev weightsSize : UInt64 := 8 * AuraCouncil.seatCount
abbrev snapshotOffset : UInt64 := 32
abbrev pollSize : UInt64 := snapshotOffset + weightsSize
abbrev firstPoll : UInt64 := weightsOffset + weightsSize
abbrev secondPoll : UInt64 := firstPoll + pollSize
abbrev recordSize : UInt64 := secondPoll + pollSize

-- Council owner 912xAxHVgYhV2ckgsdc5iv7UKW3UNAkvbrZyd5tdttqx.
-- This program never writes the board. The account can be writable elsewhere
-- in the transaction so a paired Council instruction can advance it first.
@[noinline] def checkBoard (board : AccountView) : SolanaM Unit := do
  AccountView.requireNonDup board
  let owner := AccountView.ownerPtr board
  let a ← loadU64 owner 0
  let b ← loadU64 owner 8
  let c ← loadU64 owner 16
  let d ← loadU64 owner 24
  SolanaM.require (a == 0x2452f438a1b3df76 && b == 0x642c4ec206a05a6b &&
    c == 0x71a582b251712f4c && d == 0x5b3347321acd1ec6) Err.illegalOwner
  let size ← AccountView.dataLen board
  let version ← AccountView.readDataU64 board 0
  SolanaM.require (size == AuraCouncil.boardSize && version == 1) Err.invalidAccountData

@[noinline] def admittedSeat (council : Ptr) (id : UInt64) : SolanaM Ptr := do
  let member ← AuraCouncil.seat council id
  let start ← loadU64 member AuraCouncil.admitted
  SolanaM.require (start != 0) Err.invalidAccountData
  return member

@[inline] def weightPtr (data : Ptr) (id : UInt64) : Ptr :=
  data + weightsOffset + (id - 1) * 8

-- The instruction supplies a candidate list, never an allocation. Authenticate
-- all four seats and the exact sponsor set against the completed admission.
@[noinline] def updateWeights (data council ix : Ptr) : SolanaM Unit := do
  let child ← loadU64 ix 0
  let a ← loadU64 ix 8
  let b ← loadU64 ix 16
  let c ← loadU64 ix 24
  if child == 0 then
    SolanaM.require ((a ||| b ||| c) == 0) Err.invalidInstructionData
  else
    SolanaM.require (child > AuraCouncil.founders && child != a && child != b && child != c &&
      a != b && a != c && b != c) Err.invalidInstructionData
    let member ← admittedSeat council child
    let _ ← admittedSeat council a
    let _ ← admittedSeat council b
    let _ ← admittedSeat council c
    let mask ← loadU64 member AuraCouncil.sponsors
    let supplied := AuraCouncil.sponsorBit a ||| AuraCouncil.sponsorBit b ||| AuraCouncil.sponsorBit c
    SolanaM.require (mask == supplied) Err.invalidInstructionData
    split (weightPtr data a) (weightPtr data b) (weightPtr data c) (weightPtr data child)

-- Poll layout: frozen flag, weighted Yes, weighted No, verdict, 32 snapshots.
-- Copy all live weights at the first nonempty ballot. Every later tally uses
-- this immutable poll-specific copy, including zeroes for later admissions.
@[noinline] def addBallot (data poll : Ptr) (index choice : UInt64) : SolanaM Unit := do
  if choice == 0 then return ()
  SolanaM.require (choice == 1 || choice == 2) Err.invalidAccountData
  let frozen ← loadU64 poll 0
  if frozen == 0 then
    memcpy (poll + snapshotOffset) (data + weightsOffset) weightsSize
    storeU64 poll 0 1
  let weight ← loadU64 (poll + snapshotOffset + index * 8) 0
  let _ ← addU64At (poll + choice * 8) 0 weight

-- Visit every seat, including unactivated founders, and reconcile the live
-- budget. An ordinary seat has weight exactly when admission was processed.
@[noinline] def scan (data council : Ptr) (count remaining : UInt64) : SolanaM Unit := do
  if count == 0 then
    SolanaM.require (remaining == 0) Err.invalidAccountData
  else
    let index := count - 1
    let member := council + AuraCouncil.seatsOffset + index * AuraCouncil.seatSize
    let start ← loadU64 member AuraCouncil.admitted
    let weight ← loadU64 (weightPtr data count) 0
    let funded := count <= AuraCouncil.founders || start != 0
    SolanaM.require ((weight != 0) == funded && weight <= unitWeight) Err.invalidAccountData
    let rest ← checkedSub64 remaining weight
    let a ← loadU64 member AuraCouncil.ballots
    let b ← loadU64 member (AuraCouncil.ballots + 8)
    SolanaM.require (start != 0 || (a ||| b) == 0) Err.invalidAccountData
    addBallot data (data + firstPoll) index a
    addBallot data (data + secondPoll) index b
    scan data council index rest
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

@[noinline] def finishPoll (poll : Ptr) : SolanaM Unit := do
  let yes ← loadU64 poll 8
  let no ← loadU64 poll 16
  let total ← checkedAdd64 yes no
  SolanaM.require (total <= budget) Err.invalidAccountData
  storeU64 poll 24 (verdict yes no)

def entrypoint (input : Ptr) : SolanaM Unit := do
  let accounts ← Input.numAccounts input
  SolanaM.require (accounts == 2) Err.invalidArgument
  let (sidecar, board, ix, program) ← Input.parse2 input
  SolanaM.require (ix.len == 32) Err.invalidInstructionData
  PercolatorVote.checkSized sidecar program recordSize
  checkBoard board
  let data := AccountView.dataPtr sidecar
  let council := AccountView.dataPtr board
  let stored ← loadU64 data 0
  let seq ← loadU64 council AuraCouncil.sequenceOffset
  if stored == 0 then
    AccountView.requireSigner sidecar
    SolanaM.require (seq == 0) Err.invalidAccountData
    AuraId.requireZero ix.ptr
    memset data 0 recordSize
    storeU64 data 0 1
    pubkeyCopy (data + boardKeyOffset) (AccountView.keyPtr board)
    storeU64 data weightsOffset unitWeight
    storeU64 data (weightsOffset + 8) unitWeight
    storeU64 data (weightsOffset + 16) unitWeight
    storeU64 data (weightsOffset + 24) unitWeight
  else
    SolanaM.require (stored == 1) Err.invalidAccountData
    requireKeyEq (data + boardKeyOffset) (AccountView.keyPtr board)
    let previous ← loadU64 data sequenceOffset
    AuraId.requireNext previous seq
    updateWeights data council ix.ptr
  storeU64 data (firstPoll + 8) 0
  storeU64 data (firstPoll + 16) 0
  storeU64 data (secondPoll + 8) 0
  storeU64 data (secondPoll + 16) 0
  scan data council AuraCouncil.seatCount budget
  finishPoll (data + firstPoll)
  finishPoll (data + secondPoll)
  storeU64 data sequenceOffset seq

end Foundra.AuraInfluence
