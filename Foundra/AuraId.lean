import Foundra.ForecastMarket
import LeanSVM.Verify.Specs

set_option warningAsError true

open LeanSVM

namespace Foundra.AuraId

-- Advisory issuer-signed receipt commitments. No market access or transfers.
abbrev version : UInt64 := 1
abbrev issuerOffset : UInt64 := 8
abbrev sequenceOffset : UInt64 := 40
abbrev headOffset : UInt64 := 48
abbrev countOffset : UInt64 := 80
abbrev votesOffset : UInt64 := 88
abbrev capacity : UInt64 := 64
abbrev recordSize : UInt64 := votesOffset + 32 * capacity
abbrev instructionSize : UInt64 := 112

@[noinline] def requireZero (digest : Ptr) : SolanaM Unit := do
  let a ← loadU64 digest 0
  let b ← loadU64 digest 8
  let c ← loadU64 digest 16
  let d ← loadU64 digest 24
  SolanaM.require ((a ||| b ||| c ||| d) == 0) Err.invalidInstructionData

@[inline] def requireNext (current proposed : UInt64) : SolanaM Unit := do
  let expected ← checkedAdd64 current 1
  SolanaM.require (proposed == expected) Err.invalidInstructionData

-- Check only the occupied prefix. The caller caps count before entering this loop.
@[noinline] def requireFresh (base digest : Ptr) (count : UInt64) : SolanaM Unit := do
  if count == 0 then return ()
  else
    let last := count - 1
    requireKeyNe (base + last * 32) digest Err.accountAlreadyInitialized
    requireFresh base digest last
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

@[noinline] def recordVote (data digest : Ptr) : SolanaM Unit := do
  ForecastMarket.requireDigest digest
  let count ← loadU64 data countOffset
  SolanaM.require (count < capacity) Err.invalidAccountData
  let base := data + votesOffset
  requireFresh base digest count
  pubkeyCopy (base + count * 32) digest
  storeU64 data countOffset (count + 1)

def entrypoint (input : Ptr) : SolanaM Unit := do
  let accounts ← Input.numAccounts input
  SolanaM.require (accounts == 2) Err.invalidArgument
  let (registry, issuer, ix, program) ← Input.parse2 input
  SolanaM.require (ix.len == instructionSize) Err.invalidInstructionData
  ForecastMarket.requireOwnedAccount registry program recordSize
  AccountView.requireWritable registry
  AccountView.requireNonDup issuer
  AccountView.requireSigner issuer
  let data := AccountView.dataPtr registry
  let issuerKey := AccountView.keyPtr issuer
  let kind ← loadU64 ix.ptr 0
  let seq ← loadU64 ix.ptr 8
  let previous := ix.ptr + 16
  let head := ix.ptr + 48
  let nullifier := ix.ptr + 80
  ForecastMarket.requireDigest head
  let stored ← loadU64 data 0
  if kind == 0 then
    AccountView.requireSigner registry
    SolanaM.require (stored == 0) Err.accountAlreadyInitialized
    SolanaM.require (seq == 0) Err.invalidInstructionData
    requireZero previous
    requireZero nullifier
    memset (data + countOffset) 0 (recordSize - countOffset)
    pubkeyCopy (data + issuerOffset) issuerKey
    storeU64 data 0 version
  else
    SolanaM.require (stored == version) Err.invalidAccountData
    requireKeyEq issuerKey (data + issuerOffset) Err.invalidArgument
    requireKeyEq previous (data + headOffset) Err.invalidInstructionData
    requireKeyNe previous head Err.invalidInstructionData
    let current ← loadU64 data sequenceOffset
    requireNext current seq
    if kind == 1 then requireZero nullifier
    else
      SolanaM.require (kind == 2) Err.invalidInstructionData
      recordVote data nullifier
  storeU64 data sequenceOffset seq
  pubkeyCopy (data + headOffset) head

/-- Accepted updates increment the mathematical sequence number by exactly one, without wraparound. -/
theorem nextIncrementsSequence (current proposed : UInt64) (s s' : SvmState)
    (accepted : requireNext current proposed s = .ok () s') :
    proposed.toNat = current.toNat + 1 ∧ s' = s := by
  unfold requireNext at accepted
  rw [Verify.bind_ok_iff] at accepted
  obtain ⟨expected, mid, checked, matched⟩ := accepted
  obtain ⟨_, _, exactSum, rfl⟩ := (Verify.checkedAdd64_ok_iff ..).mp checked
  obtain ⟨equal, rfl⟩ := (Verify.require_ok_iff ..).mp matched
  exact ⟨(congrArg UInt64.toNat (beq_iff_eq.mp equal)).trans exactSum, rfl⟩

/-- The executable scan accepts exactly when all recorded 32-byte keys differ
from the supplied nullifier, leaving the registry unchanged. -/
theorem scanAcceptsExactlyFresh (base digest : Ptr) (count : UInt64) (s s' : SvmState) :
    requireFresh base digest count s = .ok () s' ↔ s' = s ∧
      ∀ i : UInt64, i < count →
        Verify.readPubkey s (base + i * 32) ≠ Verify.readPubkey s digest := by
  induction count using requireFresh.induct with
  | case1 x h =>
    rw [requireFresh.eq_1, ite_eq_left h]
    have zero : x = 0 := beq_iff_eq.mp h
    simp [zero]
  | case2 x h prev ih =>
    rw [requireFresh.eq_1, ite_eq_right h]
    have nonzero : x ≠ 0 := fun hx => h (beq_iff_eq.mpr hx)
    have one : (1 : UInt64).toNat = 1 := rfl
    have positive : x.toNat ≠ 0 := fun h => nonzero (UInt64.toNat_inj.mp (by rw [h]; rfl))
    have predNat : prev.toNat = x.toNat - 1 := by
      rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)), one]
    have ltLast : prev < x := UInt64.lt_iff_toNat_lt.mpr (by omega)
    simp only [Verify.bind_ok_iff]
    constructor
    · rintro ⟨⟨⟩, mid, prior, rest⟩
      obtain ⟨lastDiff, rfl⟩ := (Verify.requireKeyNe_ok_iff ..).mp prior
      obtain ⟨same, previous⟩ := ih.mp rest
      refine ⟨same, ?_⟩
      intro i hi
      rw [UInt64.lt_iff_toNat_lt] at hi
      by_cases last : i = prev
      · rw [last]
        exact lastDiff
      · have ne : i.toNat ≠ prev.toNat := fun e => last (UInt64.toNat_inj.mp e)
        exact previous i (UInt64.lt_iff_toNat_lt.mpr (by omega))
    · rintro ⟨same, fresh⟩
      refine ⟨(), s, (Verify.requireKeyNe_ok_iff ..).mpr ⟨fresh _ ltLast, rfl⟩, ?_⟩
      exact ih.mpr ⟨same, fun i hi => fresh i (UInt64.lt_trans hi ltLast)⟩

end Foundra.AuraId
