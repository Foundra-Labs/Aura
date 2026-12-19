import Foundra.AuraId
import Foundra.PercolatorVote

set_option warningAsError true

open LeanSVM

namespace Foundra.AuraCouncil

-- Each advisory board follows exactly one Aura ID receipt registry.
abbrev boardSize : UInt64 := 4448
abbrev registryOffset : UInt64 := 8
abbrev issuerOffset : UInt64 := 40
abbrev sequenceOffset : UInt64 := 72
abbrev headOffset : UInt64 := 80
abbrev timestampOffset : UInt64 := 112
abbrev pollsOffset : UInt64 := 128
abbrev pollSize : UInt64 := 112
abbrev seatsOffset : UInt64 := 352
abbrev seatSize : UInt64 := 128
abbrev seatCount : UInt64 := 32
abbrev founders : UInt64 := 4

abbrev expires : UInt64 := 0
abbrev admitted : UInt64 := 8
abbrev circle : UInt64 := 16
abbrev revoked : UInt64 := 24
abbrev ballots : UInt64 := 32
abbrev sponsors : UInt64 := 48
abbrev touches : UInt64 := 56
abbrev generation : UInt64 := 80
abbrev session : UInt64 := 88
abbrev deadline : UInt64 := 96
abbrev firstWitness : UInt64 := 104
abbrev secondWitness : UInt64 := 112

abbrev day : UInt64 := 86400
abbrev week : UInt64 := 604800
abbrev term : UInt64 := 2592000
abbrev window : UInt64 := 600

abbrev founder : UInt64 := 1
abbrev enroll : UInt64 := 2
abbrev renew : UInt64 := 3
abbrev recover : UInt64 := 4
abbrev challenge : UInt64 := 5
abbrev appeal : UInt64 := 6
abbrev witness : UInt64 := 7
abbrev vote : UInt64 := 8

-- The public key of the receipt program, 4vYC73zZLMVzQ99ST2sfPUwqW779cH2SnFZNyShHjV4G.
@[noinline] def checkRegistry (registry : AccountView) (issuerKey head : Ptr) : SolanaM Unit := do
  AccountView.requireNonDup registry
  let owner := AccountView.ownerPtr registry
  let a ← loadU64 owner 0
  let b ← loadU64 owner 8
  let c ← loadU64 owner 16
  let d ← loadU64 owner 24
  SolanaM.require (a == 0x88ecfebaa81c4a3a && b == 0xe781230a54d347e2 &&
    c == 0x5a991862c58d3398 && d == 0x7dda79a33b9a3877) Err.illegalOwner
  let size ← AccountView.dataLen registry
  SolanaM.require (size == AuraId.recordSize) Err.invalidAccountData
  let version ← AccountView.readDataU64 registry 0
  SolanaM.require (version == AuraId.version) Err.invalidAccountData
  let data := AccountView.dataPtr registry
  requireKeyEq (data + AuraId.issuerOffset) issuerKey
  requireKeyEq (data + AuraId.headOffset) head
  ForecastMarket.requireDigest head

-- Keep the signed event time within a minute of the Solana Unix clock.
-- Both bounds also keep all term, session and allowance arithmetic in range.
@[noinline] def checkTime (now : UInt64) : SolanaM Unit := do
  let buf ← stackAlloc 40
  let rc ← getClock buf
  SolanaM.require (rc == 0) Err.unsupportedSysvar
  let clock ← loadU64 buf 32
  SolanaM.require (now > 0 && now < 0x8000000000000000 && clock < 0x8000000000000000 &&
    now <= clock + 60 && clock <= now + 60) Err.invalidInstructionData

@[noinline] def seat (data : Ptr) (id : UInt64) : SolanaM Ptr := do
  SolanaM.require (1 <= id && id <= seatCount) Err.invalidInstructionData
  return data + seatsOffset + (id - 1) * seatSize

@[noinline] def requireActive (member : Ptr) (now : UInt64) : SolanaM Unit := do
  let untilTime ← loadU64 member expires
  let suspended ← loadU64 member revoked
  SolanaM.require (now < untilTime && suspended == 0) Err.invalidAccountData

@[inline] def sponsorBit (id : UInt64) : UInt64 := (1 : UInt64) <<< (id - 1)

@[inline] def sponsorCredit (mask id : UInt64) : UInt64 :=
  if mask &&& sponsorBit id == 0 then 0 else 1

@[noinline] def activate (member : Ptr) (now origin mask : UInt64) : SolanaM Unit := do
  storeU64 member admitted now
  storeU64 member expires (now + term)
  storeU64 member circle origin
  storeU64 member sponsors mask
  storeU64 member generation 1

-- Timestamps are ordered. At the exact seven-day boundary a touch ages out.
@[noinline] def spendTouch (member : Ptr) (actor now : UInt64) : SolanaM Unit := do
  requireActive member now
  let start ← loadU64 member admitted
  SolanaM.require (actor <= founders || now >= start + day) Err.invalidAccountData
  let oldest ← loadU64 member touches
  SolanaM.require (oldest == 0 || oldest + week <= now) Err.invalidAccountData
  let middle ← loadU64 member (touches + 8)
  let newest ← loadU64 member (touches + 16)
  storeU64 member touches middle
  storeU64 member (touches + 8) newest
  storeU64 member (touches + 16) now

@[noinline] def beginSession (member : Ptr) (op id now : UInt64) : SolanaM Unit := do
  let endTime ← loadU64 member deadline
  SolanaM.require (now >= endTime) Err.accountAlreadyInitialized
  let start ← loadU64 member admitted
  let suspended ← loadU64 member revoked
  if op == enroll then
    SolanaM.require (id > founders && start == 0) Err.invalidAccountData
  else
    SolanaM.require (start != 0) Err.invalidAccountData
    if op == renew then
      let expiration ← loadU64 member expires
      SolanaM.require (suspended == 0 && expiration <= now + week) Err.invalidAccountData
    else if op == challenge then
      requireActive member now
    else if op == appeal then
      SolanaM.require (suspended == 1) Err.invalidAccountData
    else
      SolanaM.require (op == recover) Err.invalidInstructionData
  storeU64 member session op
  storeU64 member deadline (now + window)
  storeU64 member firstWitness 0
  storeU64 member secondWitness 0

-- Recovery preserves the original seat, circle, touch budget and both ballots.
@[noinline] def finishSession (member : Ptr) (id now origin third : UInt64) : SolanaM Unit := do
  let op ← loadU64 member session
  let first ← loadU64 member firstWitness
  let second ← loadU64 member secondWitness
  if op == enroll then
    activate member now origin (sponsorBit first ||| sponsorBit second ||| sponsorBit third)
  else if op == renew then
    storeU64 member expires (now + term)
  else if op == recover then
    if id > founders then
      let mask ← loadU64 member sponsors
      let matchesCount := sponsorCredit mask first + sponsorCredit mask second + sponsorCredit mask third
      SolanaM.require (matchesCount >= 2) Err.invalidAccountData
    let _ ← addU64At member generation 1
  else if op == challenge then
    storeU64 member revoked 1
  else
    SolanaM.require (op == appeal) Err.invalidAccountData
    storeU64 member revoked 0
  memset (member + session) 0 32

@[noinline] def witnessSession (data : Ptr) (id actor now : UInt64) : SolanaM Unit := do
  SolanaM.require (actor != id) Err.invalidInstructionData
  let member ← seat data id
  let endTime ← loadU64 member deadline
  SolanaM.require (now < endTime) Err.invalidAccountData
  let signer ← seat data actor
  let origin ← loadU64 signer circle
  let first ← loadU64 member firstWitness
  let second ← loadU64 member secondWitness
  spendTouch signer actor now
  if first == 0 then
    storeU64 member firstWitness actor
  else
    let a ← seat data first
    let ca ← loadU64 a circle
    SolanaM.require (origin != ca) Err.invalidArgument
    if second == 0 then
      storeU64 member secondWitness actor
    else
      let b ← seat data second
      let cb ← loadU64 b circle
      SolanaM.require (origin != cb && ca != cb) Err.invalidArgument
      requireActive a now
      requireActive b now
      finishSession member id now ca actor

@[noinline] def castVote (data member : Ptr) (poll choice now : UInt64) : SolanaM Unit := do
  requireActive member now
  SolanaM.require (poll == 1 || poll == 2) Err.invalidInstructionData
  let ballot := member + ballots + (poll - 1) * 8
  let prior ← loadU64 ballot 0
  SolanaM.require (prior == 0) Err.accountAlreadyInitialized
  let origin ← loadU64 member circle
  PercolatorVote.cast (data + pollsOffset + (poll - 1) * pollSize) origin choice
  storeU64 ballot 0 choice

@[noinline] def applyAction (data ix : Ptr) (op now : UInt64) : SolanaM Unit := do
  let id ← loadU64 ix 8
  let actor ← loadU64 ix 16
  let poll ← loadU64 ix 24
  let choice ← loadU64 ix 32
  let member ← seat data id
  if op != challenge && op != witness then
    SolanaM.require (actor == 0) Err.invalidInstructionData
  if op == vote then
    castVote data member poll choice now
  else
    SolanaM.require (poll == 0 && choice == 0) Err.invalidInstructionData
    if op == founder then
      let start ← loadU64 member admitted
      SolanaM.require (id <= founders && start == 0) Err.accountAlreadyInitialized
      activate member now id 0
    else if op == witness then
      witnessSession data id actor now
    else
      beginSession member op id now
      if op == challenge then witnessSession data id actor now

@[noinline] def checkVoteCount (data : Ptr) (registry : AccountView) : SolanaM Unit := do
  let a ← loadU64 data pollsOffset
  let b ← loadU64 data (pollsOffset + 8)
  let c ← loadU64 data (pollsOffset + pollSize)
  let d ← loadU64 data (pollsOffset + pollSize + 8)
  let count ← AccountView.readDataU64 registry AuraId.countOffset
  SolanaM.require (a + b + c + d == count) Err.invalidAccountData

def entrypoint (input : Ptr) : SolanaM Unit := do
  let accounts ← Input.numAccounts input
  SolanaM.require (accounts == 3) Err.invalidArgument
  let (board, issuer, registry, ix, program) ← Input.parse3 input
  SolanaM.require (ix.len == 80) Err.invalidInstructionData
  PercolatorVote.checkSized board program boardSize
  AccountView.requireNonDup issuer
  AccountView.requireSigner issuer
  let data := AccountView.dataPtr board
  let issuerKey := AccountView.keyPtr issuer
  let head := ix.ptr + 48
  checkRegistry registry issuerKey head
  let seq ← AccountView.readDataU64 registry AuraId.sequenceOffset
  let op ← loadU64 ix.ptr 0
  let now ← loadU64 ix.ptr 40
  checkTime now
  let stored ← loadU64 data 0
  if op == 0 then
    AccountView.requireSigner board
    SolanaM.require (stored == 0 && seq == 0) Err.accountAlreadyInitialized
    AuraId.requireZero (ix.ptr + 8)
    memset data 0 boardSize
    storeU64 data 0 1
    pubkeyCopy (data + registryOffset) (AccountView.keyPtr registry)
    pubkeyCopy (data + issuerOffset) issuerKey
  else
    SolanaM.require (stored == 1) Err.invalidAccountData
    requireKeyEq (data + registryOffset) (AccountView.keyPtr registry)
    requireKeyEq (data + issuerOffset) issuerKey
    let previous ← loadU64 data sequenceOffset
    AuraId.requireNext previous seq
    let priorTime ← loadU64 data timestampOffset
    SolanaM.require (priorTime <= now) Err.invalidInstructionData
    applyAction data ix.ptr op now
  checkVoteCount data registry
  storeU64 data sequenceOffset seq
  pubkeyCopy (data + headOffset) head
  storeU64 data timestampOffset now

/-- The vote handler requires an unexpired, unsuspended seat with an empty
ballot for the chosen poll before invoking the Percolator tally. -/
theorem acceptedVoteRequiresActiveUnusedSeat (data member : Ptr) (poll choice now : UInt64)
    (s s' : SvmState) (accepted : castVote data member poll choice now s = .ok () s') :
    now < s.readU64 (member + expires) ∧ s.readU64 (member + revoked) = 0 ∧
    (poll = 1 ∨ poll = 2) ∧ s.readU64 (member + ballots + (poll - 1) * 8) = 0 := by
  simp only [castVote, requireActive, Verify.bind_ok_iff, Verify.loadU64_ok_iff,
    Verify.require_ok_iff, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
    beq_iff_eq, UInt64.add_zero] at accepted
  simp [expires]
  grind

/-- A fourth touch within the rolling week is rejected before any timestamp changes. -/
theorem acceptedTouchRequiresAllowance (member : Ptr) (actor now : UInt64)
    (s s' : SvmState) (accepted : spendTouch member actor now s = .ok () s') :
    (actor ≤ founders ∨ now ≥ s.readU64 (member + admitted) + day) ∧
    (s.readU64 (member + touches) = 0 ∨ s.readU64 (member + touches) + week ≤ now) := by
  simp only [spendTouch, requireActive, Verify.bind_ok_iff, Verify.loadU64_ok_iff,
    Verify.require_ok_iff, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
    beq_iff_eq, UInt64.add_zero] at accepted
  grind

/-- The final check reconciles both polls with the linked registry's nullifier count. -/
theorem receiptCountMatchesPolls (data : Ptr) (registry : AccountView) (s s' : SvmState)
    (accepted : checkVoteCount data registry s = .ok () s') :
    s.readU64 (data + pollsOffset) + s.readU64 (data + (pollsOffset + 8)) +
      s.readU64 (data + (pollsOffset + pollSize)) + s.readU64 (data + (pollsOffset + pollSize + 8)) =
      s.readU64 (registry + (ABI.accDataOffset + AuraId.countOffset)) := by
  simp only [checkVoteCount, Verify.bind_ok_iff, Verify.loadU64_ok_iff, AccountView.readDataU64,
    Verify.rawLoadU64_ok_iff, Verify.require_ok_iff, beq_iff_eq] at accepted
  grind

end Foundra.AuraCouncil
