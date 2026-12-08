import Foundra.ForecastMarket
import Foundra.ReceiptAnchor

set_option warningAsError true

open LeanSVM

namespace Foundra.ConditionalAction

abbrev recordSize : UInt64 := 280
abbrev waiting : UInt64 := 1
abbrev delivered : UInt64 := 2
abbrev available : UInt64 := 3
abbrev claimed : UInt64 := 4

abbrev outsideWindow : UInt64 := 1
abbrev capExceeded : UInt64 := 2

abbrev cutoffOffset : UInt64 := 8
abbrev expiryOffset : UInt64 := 16
abbrev capOffset : UInt64 := 24
abbrev amountOffset : UInt64 := 32
abbrev decisionSlotOffset : UInt64 := 40
abbrev claimSlotOffset : UInt64 := 48
abbrev approverOffset : UInt64 := 56
abbrev receiptProgramOffset : UInt64 := 88
abbrev receiptAddressOffset : UInt64 := 120
abbrev publisherOffset : UInt64 := 152
abbrev receiptDigestOffset : UInt64 := 184
abbrev delegateOffset : UInt64 := 216
abbrev actionDigestOffset : UInt64 := 248

@[inline] def requireAdmission (status now cutoff : UInt64) : SolanaM Unit :=
  if status ≠ waiting then SolanaM.fail Err.invalidAccountData
  else if cutoff ≤ now then SolanaM.fail outsideWindow
  else SolanaM.pure ()

@[inline] def requireRelease (status now cutoff expiry : UInt64) : SolanaM Unit :=
  if status ≠ waiting then SolanaM.fail Err.invalidAccountData
  else if now < cutoff ∨ expiry ≤ now then SolanaM.fail outsideWindow
  else SolanaM.pure ()

@[inline] def requireClaim (status now expiry amount cap : UInt64) : SolanaM Unit :=
  if status ≠ available then SolanaM.fail Err.invalidAccountData
  else if expiry ≤ now then SolanaM.fail outsideWindow
  else if amount = 0 ∨ cap < amount then SolanaM.fail capExceeded
  else SolanaM.pure ()

theorem admissionClosesAtCutoff (now cutoff : UInt64) (s : SvmState) (late : cutoff ≤ now) :
    requireAdmission waiting now cutoff s = .err outsideWindow s := by
  simp [requireAdmission, late, SolanaM.fail]

theorem deliveryPreventsRelease (now cutoff expiry : UInt64) (s : SvmState) :
    requireRelease delivered now cutoff expiry s = .err Err.invalidAccountData s := by
  have decided : delivered ≠ waiting := by decide
  simp [requireRelease, decided, SolanaM.fail]

theorem releaseRequiresMissedCutoff (status now cutoff expiry : UInt64) (s next : SvmState)
    (accepted : requireRelease status now cutoff expiry s = .ok () next) :
    status = waiting ∧ cutoff ≤ now ∧ now < expiry ∧ next = s := by
  by_cases decided : status ≠ waiting
  · simp [requireRelease, decided, SolanaM.fail] at accepted
  by_cases outside : now < cutoff ∨ expiry ≤ now
  · simp [requireRelease, decided, outside, SolanaM.fail] at accepted
  simp [requireRelease, decided, outside, SolanaM.pure] at accepted
  exact ⟨Decidable.not_not.mp decided, UInt64.not_lt.mp (fun h => outside (Or.inl h)),
    UInt64.not_le.mp (fun h => outside (Or.inr h)), accepted.symm⟩

theorem claimedActionCannotClaimAgain (now expiry amount cap : UInt64) (s : SvmState) :
    requireClaim claimed now expiry amount cap s = .err Err.invalidAccountData s := by
  have unavailable : claimed ≠ available := by decide
  simp [requireClaim, unavailable, SolanaM.fail]

theorem claimRequiresLiveCapacity (status now expiry amount cap : UInt64) (s next : SvmState)
    (accepted : requireClaim status now expiry amount cap s = .ok () next) :
    status = available ∧ now < expiry ∧ 0 < amount ∧ amount ≤ cap ∧ next = s := by
  by_cases unavailable : status ≠ available
  · simp [requireClaim, unavailable, SolanaM.fail] at accepted
  by_cases expired : expiry ≤ now
  · simp [requireClaim, unavailable, expired, SolanaM.fail] at accepted
  by_cases invalid : amount = 0 ∨ cap < amount
  · simp [requireClaim, unavailable, expired, invalid, SolanaM.fail] at accepted
  simp [requireClaim, unavailable, expired, invalid, SolanaM.pure] at accepted
  exact ⟨Decidable.not_not.mp unavailable, UInt64.not_le.mp expired,
    UInt64.pos_iff_ne_zero.mpr (fun h => invalid (Or.inl h)),
    UInt64.not_lt.mp (fun h => invalid (Or.inr h)), accepted.symm⟩

@[inline] def initializeRecord (record approver : AccountView) (ix : ByteSlice) : SolanaM Unit := do
  SolanaM.require (ix.len == 224) Err.invalidInstructionData
  AccountView.requireSigner record
  AccountView.requireSigner approver
  let status ← AccountView.readDataU64 record 0
  SolanaM.require (status == 0) Err.accountAlreadyInitialized
  let cutoff ← loadU64 ix.ptr 8
  let expiry ← loadU64 ix.ptr 16
  let cap ← loadU64 ix.ptr 24
  let now ← getClockSlot
  SolanaM.require (now < cutoff && cutoff < expiry) outsideWindow
  SolanaM.require (cap != 0) capExceeded
  ForecastMarket.requireDigest (ix.ptr + 128)
  ForecastMarket.requireDigest (ix.ptr + 192)
  let data := AccountView.dataPtr record
  pubkeyCopy (data + approverOffset) (AccountView.keyPtr approver)
  pubkeyCopy (data + receiptProgramOffset) (ix.ptr + 32)
  pubkeyCopy (data + receiptAddressOffset) (ix.ptr + 64)
  pubkeyCopy (data + publisherOffset) (ix.ptr + 96)
  pubkeyCopy (data + receiptDigestOffset) (ix.ptr + 128)
  pubkeyCopy (data + delegateOffset) (ix.ptr + 160)
  pubkeyCopy (data + actionDigestOffset) (ix.ptr + 192)
  AccountView.writeDataU64 record cutoffOffset cutoff
  AccountView.writeDataU64 record expiryOffset expiry
  AccountView.writeDataU64 record capOffset cap
  AccountView.writeDataU64 record amountOffset 0
  AccountView.writeDataU64 record decisionSlotOffset 0
  AccountView.writeDataU64 record claimSlotOffset 0
  AccountView.writeDataU64 record 0 waiting

@[inline] def admit (record receipt : AccountView) (ix : ByteSlice) : SolanaM Unit := do
  SolanaM.require (ix.len == 8) Err.invalidInstructionData
  let data := AccountView.dataPtr record
  ForecastMarket.requireOwnedAccount receipt (data + receiptProgramOffset) ReceiptAnchor.recordSize
  requireKeyEq (AccountView.keyPtr receipt) (data + receiptAddressOffset) Err.invalidAccountData
  let version ← AccountView.readDataU64 receipt 0
  SolanaM.require (version == 1) Err.uninitializedAccount
  let receiptData := AccountView.dataPtr receipt
  requireKeyEq (receiptData + ReceiptAnchor.publisherOffset) (data + publisherOffset) Err.invalidAccountData
  requireKeyEq (receiptData + ReceiptAnchor.digestOffset) (data + receiptDigestOffset) Err.invalidAccountData
  let status ← AccountView.readDataU64 record 0
  let cutoff ← AccountView.readDataU64 record cutoffOffset
  let now ← getClockSlot
  requireAdmission status now cutoff
  AccountView.writeDataU64 record decisionSlotOffset now
  AccountView.writeDataU64 record 0 delivered

@[inline] def release (record : AccountView) : SolanaM Unit := do
  let status ← AccountView.readDataU64 record 0
  let cutoff ← AccountView.readDataU64 record cutoffOffset
  let expiry ← AccountView.readDataU64 record expiryOffset
  let now ← getClockSlot
  requireRelease status now cutoff expiry
  AccountView.writeDataU64 record decisionSlotOffset now
  AccountView.writeDataU64 record 0 available

@[inline] def claim (record delegate : AccountView) (ix : ByteSlice) : SolanaM Unit := do
  SolanaM.require (ix.len == 48) Err.invalidInstructionData
  AccountView.requireSigner delegate
  let data := AccountView.dataPtr record
  requireKeyEq (AccountView.keyPtr delegate) (data + delegateOffset) Err.incorrectProgramId
  requireKeyEq (ix.ptr + 16) (data + actionDigestOffset) Err.invalidInstructionData
  let status ← AccountView.readDataU64 record 0
  let expiry ← AccountView.readDataU64 record expiryOffset
  let cap ← AccountView.readDataU64 record capOffset
  let amount ← loadU64 ix.ptr 8
  let now ← getClockSlot
  requireClaim status now expiry amount cap
  AccountView.writeDataU64 record amountOffset amount
  AccountView.writeDataU64 record claimSlotOffset now
  AccountView.writeDataU64 record 0 claimed

def entrypoint (input : Ptr) : SolanaM Unit := do
  let count ← Input.numAccounts input
  if count == 1 then
    let (record, ix, program) ← Input.parse1 input
    ForecastMarket.requireOwnedAccount record program recordSize
    AccountView.requireWritable record
    SolanaM.require (ix.len == 8) Err.invalidInstructionData
    let op ← loadU64 ix.ptr 0
    SolanaM.require (op == 3) Err.invalidInstructionData
    release record
  else
    SolanaM.require (count == 2) Err.invalidArgument
    let (record, other, ix, program) ← Input.parse2 input
    ForecastMarket.requireOwnedAccount record program recordSize
    AccountView.requireWritable record
    AccountView.requireNonDup other
    SolanaM.require (ix.len >= 8) Err.invalidInstructionData
    let op ← loadU64 ix.ptr 0
    if op == 1 then initializeRecord record other ix
    else if op == 2 then admit record other ix
    else if op == 4 then claim record other ix
    else SolanaM.fail Err.invalidInstructionData

end Foundra.ConditionalAction
