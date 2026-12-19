import Foundra.AuraEarned

set_option warningAsError true
open LeanSVM

namespace Foundra.AuraEarned.Example

-- Two ordinary ABI accounts, with 5,000 and zero bytes of account data.
def input : Ptr := 0x400000000
def account : Ptr := input + 8
def data : Ptr := input + 96
def actor : Ptr := input + 15344
def ix : Ptr := input + 25688

-- Aligned offsets from input. Unlisted bytes are zero.
private def word (off : Nat) : UInt64 :=
  if 1088 ≤ off && off < 15344 then 0
  else if off == 0 then 2
  -- Version-one record, no prior jobs or issued weight.
  else if off == 8 then 0x100ff
  else if off == 16 then 105
  else if off == 48 then 106
  else if off == 88 then 5000
  else if off == 96 then 1
  else if off == 136 then 101
  else if off == 168 then 1001
  -- Snapshot at data + 552. One founder in circle one voted Yes on poll one.
  else if off == 648 then 1
  else if off == 656 then 103
  else if off == 688 then 102
  else if off == 720 then 2
  else if off == 728 then 1002
  else if off == 760 then 1700000000
  else if off == 776 || off == 792 || off == 856 || off == 864 || off == 872 then 1
  else if off == 1000 then 1702591900
  else if off == 1008 then 1699999900
  else if off == 1016 || off == 1032 || off == 1080 then 1
  -- An independent signing account, distinct from the Council issuer.
  else if off == 15344 then 0x1ff
  else if off == 15352 then 110
  -- Claim job zero with Yes mask 1 and No mask 0 for the matching proposal.
  else if off == 25680 then 64
  else if off == 25688 || off == 25704 then 1
  else if off == 25720 then 1001
  else if off == 25752 then 106
  else 0

def start : SvmState := {
  unixTimestamp := 1700000001
  mem := fun p =>
    let off := (p - input).toNat
    (word (off - off % 8) >>> UInt64.ofNat (off % 8 * 8)).toUInt8
}

-- Preserve the entire resulting record and instruction, changing just the signer key.
def retry (t : SvmState) : SvmState :=
  t.writeU64 (AccountView.keyPtr actor) 111

private def check (step : SvmStep Unit) : Bool :=
  match step with
  | .ok () t =>
    t.readU64 (data + issuedOffset) == reward &&
    t.readU64 (jobPtr data 0) == 1 &&
    t.readU64 (jobPtr data 0 + 8) == 110 &&
    (retry t).readU64 (AccountView.keyPtr actor) == 111 &&
    match entrypoint input (retry t) with
    | .err code _ => code == Err.accountAlreadyInitialized
    | .ok .. => false
  | .err .. => false

set_option maxHeartbeats 3000000 in
private theorem computed : check (entrypoint input start) = true := by decide +kernel

/-- The same job cannot be earned again by a different signer. Both calls
    run through the full program, including the two-account parser. -/
theorem differentSignerReplay :
    ∃ t u, entrypoint input start = .ok () t ∧
      t.readU64 (data + issuedOffset) = reward ∧
      t.readU64 (jobPtr data 0) = 1 ∧
      t.readU64 (jobPtr data 0 + 8) = 110 ∧
      (retry t).readU64 (AccountView.keyPtr actor) = 111 ∧
      entrypoint input (retry t) = .err Err.accountAlreadyInitialized u := by
  have h := computed
  generalize entrypoint input start = step at *
  cases step with
  | err => contradiction
  | ok _ t =>
    simp only [check, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨⟨issued, status⟩, credit⟩, signer⟩, rejected⟩ := h
    split at rejected
    · rename_i code u failed
      simp only [beq_iff_eq] at rejected
      exact ⟨t, u, rfl, issued, status, credit, signer, rejected ▸ failed⟩
    · contradiction

/-- A successful claim exists, starting with no issuance and awarding one share. -/
theorem exampleClaim :
    ∃ (input data ix account actor program : Ptr) (s t : SvmState),
      Input.parse2 input s = .ok (account, actor, (⟨ix, 64⟩ : LeanSVM.ByteSlice), program) s ∧
      data = AccountView.dataPtr account ∧ data.toNat + 5000 ≤ 2^64 ∧
      (AccountView.keyPtr actor).toNat + 32 ≤ 2^64 ∧
      (data.toNat + 5000 ≤ (AccountView.keyPtr actor).toNat ∨
       (AccountView.keyPtr actor).toNat + 32 ≤ data.toNat) ∧
      s.readU64 data = 1 ∧ entrypoint input s = .ok () t ∧
      s.readU64 ix = 1 ∧ s.readU64 (ix + 8) = 0 ∧
      s.readU64 (data + issuedOffset) = 0 ∧ t.readU64 (data + issuedOffset) = reward := by
  have parsed : Input.parse2 input start =
      .ok (account, actor, (⟨ix, 64⟩ : LeanSVM.ByteSlice), ix + 64) start := by rfl'
  obtain ⟨t, _, ok, issued, _⟩ := differentSignerReplay
  refine ⟨input, data, ix, account, actor, ix + 64, start, t, parsed, rfl, ?_, ?_, ?_, ?_, ok,
    ?_, ?_, ?_, issued⟩
  all_goals decide +kernel

end Foundra.AuraEarned.Example
