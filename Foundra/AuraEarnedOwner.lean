import Foundra.AuraEarnedReport
import LeanSVM.Verify.Footprint

set_option warningAsError true

open LeanSVM LeanSVM.Verify
namespace Foundra.AuraEarned

variable {data owner : Ptr} {j x y : UInt64} {s t : SvmState}

/-- The pre-state must contain an unspent claim under the supplied public key. -/
theorem castOwner (run : cast data owner j x y s = .ok () t) :
    s.readU64 (jobPtr data j) = 1 ∧
    readPubkey s (jobPtr data j + 8) = readPubkey s owner := by
  simp only [cast, bind_ok_iff, require_ok_iff, loadU64_ok_iff, beq_iff_eq, UInt64.add_zero] at run
  obtain ⟨_,_,⟨rfl,rfl⟩, _,_,⟨claimed,rfl⟩, ⟨⟩,_,key,_⟩ := run
  exact ⟨claimed, ((requireKeyEq_ok_iff ..).mp key).1⟩

private theorem ownerAddresses (bound : data.toNat + 5000 ≤ 2^64) (valid : j < 8) :
    (jobPtr data j).toNat = data.toNat + 104 + j.toNat * 56 ∧
    (jobPtr data j + 8).toNat = (jobPtr data j).toNat + 8 ∧
    (jobPtr data j).toNat + 56 ≤ data.toNat + 552 := by
  have hj : j.toNat < 8 := UInt64.lt_iff_toNat_lt.mp valid
  have addr : (jobPtr data j).toNat = data.toNat + 104 + j.toNat * 56 := by
    rw [jobPtr, UInt64.toNat_add, UInt64.toNat_add, UInt64.toNat_mul]
    change ((data.toNat + 104) % 2^64 + j.toNat * 56 % 2^64) % 2^64 = _
    rw [Nat.mod_eq_of_lt (show data.toNat + 104 < 2^64 by omega),
      Nat.mod_eq_of_lt (show j.toNat * 56 < 2^64 by omega), Nat.mod_eq_of_lt (by omega)]
  refine ⟨addr, u64_add_toNat_noWrap ?_, by omega⟩
  change (jobPtr data j).toNat + 8 < _
  omega

private theorem otherKey {p q : Ptr} (st : SvmState) (v : UInt64)
    (hp : p.toNat + 8 ≤ 2^64) (hq : q.toNat + 32 ≤ 2^64)
    (apart : p.toNat + 8 ≤ q.toNat ∨ q.toNat + 32 ≤ p.toNat) :
    readPubkey (st.writeU64 p v) q = readPubkey st q := by
  have write : storeU64 p 0 v st = .ok () (st.writeU64 p v) :=
    (storeU64_ok_iff ..).mpr (by rw [UInt64.add_zero])
  apply (WritesWithin.storeU64 p 0 v (by rwa [UInt64.add_zero])).readPubkey_disjoint_span write hq
  rw [UInt64.add_zero]
  exact apart

/-- A ballot spends the job without modifying any owner, including its own. -/
theorem castPreservesOwners (bound : data.toNat + 5000 ≤ 2^64) (valid : j < 8)
    (run : cast data owner j x y s = .ok () t) :
    ∀ k : UInt64, k < 8 → readPubkey t (jobPtr data k + 8) = readPubkey s (jobPtr data k + 8) := by
  simp only [cast, bind_ok_iff, require_ok_iff, loadU64_ok_iff, storeU64_ok_iff,
    checkedAdd64_ok_iff, UInt64.add_zero] at run
  obtain ⟨_,_,⟨_,rfl⟩, _,_,⟨_,rfl⟩, ⟨⟩,_,key, _,_,⟨_,rfl⟩,run⟩ := run
  obtain ⟨_,rfl⟩ := (requireKeyEq_ok_iff ..).mp key
  obtain ⟨_,_,⟨_,rfl⟩, _,_,⟨_,rfl⟩, _,_,⟨_,rfl⟩, _,_,⟨_,_,_,rfl⟩,
    _,_,⟨_,_,_,rfl⟩, _,_,⟨_,_,_,rfl⟩, _,_,⟨_,rfl⟩, _,_,rfl, _,_,rfl, _,_,rfl, rfl⟩ := run
  intro k hk
  obtain ⟨slot,_,endSlot⟩ := ownerAddresses bound valid
  obtain ⟨other,otherKeyAddr,endOther⟩ := ownerAddresses bound hk
  have addr (off : UInt64) (small : off.toNat ≤ 32) :=
    u64_add_toNat_noWrap (a := data) (b := off) (by omega)
  have yes : (data + yesOffset).toNat = data.toNat + 16 := addr yesOffset (by decide)
  have no : (data + noOffset).toNat = data.toNat + 24 := addr noOffset (by decide)
  have verdict : (data + verdictOffset).toNat = data.toNat + 32 := addr verdictOffset (by decide)
  simp (disch := omega) only [otherKey]

/-- A claim installs the original 32-byte key and leaves all other keys
    unchanged. The signer key and the record must occupy separate ABI spans. -/
theorem claimOwner (bound : data.toNat + 5000 ≤ 2^64) (valid : j < 8)
    (ownerBound : owner.toNat + 32 ≤ 2^64)
    (apart : data.toNat + 5000 ≤ owner.toNat ∨ owner.toNat + 32 ≤ data.toNat)
    (run : claim data owner j x y s = .ok () t) :
    readPubkey t (jobPtr data j + 8) = readPubkey s owner ∧
    ∀ k : UInt64, k < 8 → k ≠ j →
      readPubkey t (jobPtr data k + 8) = readPubkey s (jobPtr data k + 8) := by
  simp only [claim, bind_ok_iff, require_ok_iff, loadU64_ok_iff, storeU64_ok_iff,
    checkedAdd64_ok_iff, UInt64.add_zero] at run
  obtain ⟨_,_,⟨_,rfl⟩, _,_,⟨_,rfl⟩, _,_,⟨_,rfl⟩, ⟨⟩,_,report,run⟩ := run
  obtain rfl := reportPure report
  obtain ⟨_,_,⟨_,rfl⟩, _,_,⟨_,_,_,rfl⟩, _,_,⟨_,rfl⟩, ⟨⟩,_,copy,
    _,_,rfl, _,_,rfl, _,_,rfl, rfl⟩ := run
  obtain ⟨slot,keyAddr,endSlot⟩ := ownerAddresses bound valid
  have sep : spansDisjoint (jobPtr data j + 8) 32 owner 32 := by
    change (jobPtr data j + 8).toNat + 32 ≤ owner.toNat ∨
      owner.toNat + 32 ≤ (jobPtr data j + 8).toNat
    omega
  obtain rfl := (pubkeyCopy_ok_iff _ _ _ _ sep (by omega) ownerBound).mp copy
  have issued : (data + issuedOffset).toNat = data.toNat + 8 :=
    u64_add_toNat_noWrap (by change data.toNat + 8 < _; omega)
  have addr (off : UInt64) (small : off.toNat ≤ 48) :=
    u64_add_toNat_noWrap (a := jobPtr data j) (b := off) (by omega)
  have first : (jobPtr data j + 40).toNat = (jobPtr data j).toNat + 40 := addr 40 (by decide)
  have second : (jobPtr data j + 48).toNat = (jobPtr data j).toNat + 48 := addr 48 (by decide)
  constructor
  · simp (disch := omega) only [otherKey, readPubkey_writePubkey_same]
  · intro k hk distinct
    obtain ⟨other,otherKeyAddr,endOther⟩ := ownerAddresses bound hk
    have ne : k.toNat ≠ j.toNat := fun eq => distinct (UInt64.toNat_inj.mp eq)
    simp (disch := omega) only [otherKey]
    apply readPubkey_writePubkey_disjoint _ _ _ _ (by omega) (by omega)
    change (jobPtr data j + 8).toNat + 32 ≤ (jobPtr data k + 8).toNat ∨
      (jobPtr data k + 8).toNat + 32 ≤ (jobPtr data j + 8).toNat
    omega

end Foundra.AuraEarned
