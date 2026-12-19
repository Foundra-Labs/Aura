import Foundra.AuraProvenance
import LeanSVM.Verify.Specs

/-! V9 hashes the program, event key, observer wallet and 160 instruction
    bytes in that order. The descriptor table and digest occupy 96 bytes
    entirely within the first stack frame, away from the serialized input. -/
set_option warningAsError true
open LeanSVM LeanSVM.Verify
namespace Foundra.AuraProvenance.Message

abbrev table : Ptr := 0x200000fc0
abbrev output : Ptr := 0x200000fa0

def inputBytes (s : SvmState) (program key wallet ptr : Ptr) :=
  s.readBytes program 32 ++ s.readBytes key 32 ++ s.readBytes wallet 32 ++ s.readBytes ptr 160

private def prepared (s : SvmState) (program key wallet ptr : Ptr) :=
  let t := {s with stackSp := table}
  let t := t.writeU64 table program
  let t := t.writeU64 (table+8) 32
  let t := t.writeU64 (table+16) key
  let t := t.writeU64 (table+24) 32
  let t := t.writeU64 (table+32) wallet
  let t := t.writeU64 (table+40) 32
  let t := t.writeU64 (table+48) ptr
  t.writeU64 (table+56) 160

variable {s t : SvmState} {program key wallet ptr digest : Ptr}

private def finish (d : Ptr) : SolanaM Ptr := do
  let digest ← stackAlloc 32
  let code ← sha256 d 4 digest
  SolanaM.require (code == 0) Err.invalidArgument
  return digest

private theorem finishWith (u : SvmState) (h : u.stackSp = table) :
    let a := {u with stackSp := output}
    finish table u = .ok output
      (a.writeBytes output (Sha256.hash (a.readSliceVec table (4:UInt64).toNat))) := by
  have alloc : stackAlloc 32 u = .ok output {u with stackSp := output} := by
    apply (stackAlloc_ok_iff ..).mpr
    exact ⟨by rw [h]; rfl,rfl⟩
  have hash (z : SvmState) :
      LeanSVM.sha256 table 4 output z =
      .ok 0 (z.writeBytes output (Sha256.hash (z.readSliceVec table (4:UInt64).toNat))) := by
    unfold LeanSVM.sha256 sysSha256
    rw [ite_eq_right (by decide)]
  simp only [finish,bind,SolanaM.bind,alloc,hash,SolanaM.require,beq_self_eq_true,
    ↓reduceIte,SolanaM.pure]
  <;> rfl

private def fill (program key wallet ptr : Ptr) (k : Ptr → SolanaM Ptr) : SolanaM Ptr := do
  let d ← stackAlloc 64
  storeU64 d 0 program
  storeU64 d 8 32
  storeU64 d 16 key
  storeU64 d 24 32
  storeU64 d 32 wallet
  storeU64 d 40 32
  storeU64 d 48 ptr
  storeU64 d 56 160
  k d

private theorem writeNext (a off v : UInt64) (k : Unit → SolanaM Ptr) (u : SvmState) :
    (storeU64 a off v >>= k) u = k () (u.writeU64 (a+off) v) := rfl

private theorem filled (sp : s.stackSp = 0x200001000) (program key wallet ptr : Ptr) :
    ∀ k, fill program key wallet ptr k s = k table (prepared s program key wallet ptr) := by
  intro k
  have start : stackAlloc 64 s = .ok table {s with stackSp := table} := by
    apply (stackAlloc_ok_iff ..).mpr
    exact ⟨by rw [sp]; rfl,rfl⟩
  have alloc (next : Ptr → SolanaM Ptr) :
      (stackAlloc 64 >>= next) s = next table {s with stackSp := table} := by
    simp only [bind,SolanaM.bind,start]
  simp only [fill,alloc,writeNext,UInt64.add_zero]
  <;> rfl

private theorem setup (sp : s.stackSp = 0x200001000) (program key wallet ptr : Ptr) :
    message program key wallet ptr s = finish table (prepared s program key wallet ptr) := by
  change fill program key wallet ptr finish s = _
  exact filled sp _ _ _ _ finish

theorem available (sp : s.stackSp = 0x200001000) (program key wallet ptr : Ptr) :
    ∃ t, message program key wallet ptr s = .ok output t := by
  rw [setup sp,finishWith _ rfl]
  exact ⟨_,rfl⟩

private theorem layout (s : SvmState) (a : UInt64) (bytes : List UInt8) :
    (s.writeBytes a bytes).stackSp = s.stackSp ∧ (s.writeBytes a bytes).slot = s.slot := by
  induction bytes generalizing s a with
  | nil => exact ⟨rfl,rfl⟩
  | cons b rest ih => exact ih (s.writeU8 a b) (a+1)

private theorem sameMem (u : SvmState) (x : Ptr) :
    ({u with stackSp := output} : SvmState).mem x = u.mem x := rfl

private theorem unchanged (s : SvmState) (program key wallet ptr x : Ptr)
    (lo : 0x400000000 ≤ x) : ({prepared s program key wallet ptr with stackSp := output} : SvmState).mem x = s.mem x := by
  rw [sameMem]
  have hi := UInt64.le_iff_toNat_le.mp lo
  unfold prepared
  simp (disch := decide) only [writeU64_stack_preserves_acc_mem _ _ _ _ _ hi]
  <;> rfl

theorem facts (sp : s.stackSp = 0x200001000)
    (ok : message program key wallet ptr s = .ok digest t) :
    digest = 0x200000fa0 ∧ t.stackSp = 0x200000fa0 ∧ t.slot = s.slot ∧
    ∀ x : UInt64, 0x400000000 ≤ x → t.mem x = s.mem x := by
  rw [setup sp,finishWith _ rfl] at ok
  obtain ⟨rfl,rfl⟩ := SvmStep.ok.inj ok
  refine ⟨rfl,(layout ..).1,(layout ..).2,?_⟩
  intro x lo
  rw [SvmState.writeBytes_mem_outside]
  · exact unchanged _ _ _ _ _ _ lo
  · rw [Sha256.hash_length]
    decide
  · rw [Sha256.hash_length]
    exact .inr (Nat.le_trans (by decide) (UInt64.le_iff_toNat_le.mp lo))


def InputSpan (p : Ptr) (n : Nat) : Prop :=
  0x400000000 ≤ p ∧ p.toNat + n ≤ 2^64

private theorem readBytesKept (s : SvmState) (program key wallet ptr : Ptr)
    (p : Ptr) (n : Nat) (bound : InputSpan p n) :
    let u := {prepared s program key wallet ptr with stackSp := output}
    u.readBytes p n = s.readBytes p n := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih =>
    dsimp only
    rw [SvmState.readBytes,SvmState.readBytes]
    congr 1
    · exact unchanged _ _ _ _ _ _ bound.1
    · cases n with
      | zero => rfl
      | succ n =>
        apply ih
        obtain ⟨lo,hi⟩ := bound
        have a := UInt64.le_iff_toNat_le.mp lo
        have b : (1:UInt64).toNat = 1 := rfl
        have c := u64_add_toNat_noWrap (a := p) (b := 1) (by omega)
        exact ⟨UInt64.le_iff_toNat_le.mpr (by omega),by omega⟩

private theorem sameRead (u : SvmState) (x : Ptr) :
    ({u with stackSp := output} : SvmState).readU64 x = u.readU64 x := rfl

private theorem shape (u : SvmState) (program key wallet ptr : Ptr)
    (a : u.readU64 table = program) (b : u.readU64 (table+8) = 32)
    (c : u.readU64 (table+16) = key) (d : u.readU64 (table+24) = 32)
    (e : u.readU64 (table+32) = wallet) (f : u.readU64 (table+40) = 32)
    (g : u.readU64 (table+48) = ptr) (h : u.readU64 (table+56) = 160) :
    u.readSliceVec table 4 = inputBytes u program key wallet ptr := by
  simp [SvmState.readSliceVec,UInt64.add_assoc,a,b,c,d,e,f,g,h,inputBytes]

local instance (a b c d : UInt64) : Decidable (spansDisjoint a b c d) := by
  unfold spansDisjoint
  infer_instance

private theorem descriptors (s : SvmState) (program key wallet ptr : Ptr) :
    let u := {prepared s program key wallet ptr with stackSp := output}
    u.readSliceVec table 4 = inputBytes u program key wallet ptr := by
  apply shape
  all_goals
    simp (disch := decide) only [
      sameRead,prepared,readU64_writeU64_same',readU64_writeU64_disjoint_span]

private theorem digestStored (s : SvmState) (bytes : List UInt8) :
    (s.writeBytes output (Sha256.hash bytes)).readBytes output 32 = Sha256.hash bytes := by
  have len := Sha256.hash_length bytes
  have proof := SvmState.readBytes_writeBytes_same s output (Sha256.hash bytes) (by rw [len]; decide)
  rwa [len] at proof

/-- Exact 256-byte preimage in original input memory and SHA-256 digest. -/
theorem exactDigest (sp : s.stackSp = 0x200001000)
    (a : InputSpan program 32) (b : InputSpan key 32) (c : InputSpan wallet 32) (d : InputSpan ptr 160)
    (ok : message program key wallet ptr s = .ok digest t) :
    t.readBytes digest 32 = Sha256.hash (inputBytes s program key wallet ptr) := by
  rw [setup sp,finishWith _ rfl] at ok
  obtain ⟨rfl,rfl⟩ := SvmStep.ok.inj ok
  rw [digestStored]
  apply congrArg Sha256.hash
  rw [show (4:UInt64).toNat = 4 from rfl, descriptors]
  unfold inputBytes
  rw [readBytesKept _ _ _ _ _ _ _ a, readBytesKept _ _ _ _ _ _ _ b,
      readBytesKept _ _ _ _ _ _ _ c, readBytesKept _ _ _ _ _ _ _ d]

end Foundra.AuraProvenance.Message
