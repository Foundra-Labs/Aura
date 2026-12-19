import Foundra.AuraProvenanceTouch

/-! Exact source characterization of the Instructions sysvar checks.
    Native signature verification and authentic sysvar delivery are
    explicit Solana runtime assumptions. No cryptographic axiom is added. -/
set_option warningAsError true
open LeanSVM LeanSVM.Verify
namespace Foundra.AuraProvenanceTouch

variable {s t : SvmState} {p q program credential sensor digest : Ptr}
    {sig key : UInt16} {size : UInt64} {instructions : AccountView}

def Sysvar (s : SvmState) (a : AccountView) : Prop :=
  s.mem a = ABI.nonDupMarker ∧
  s.readU64 (AccountView.keyPtr a) = 0x66d17b1817d5a706 ∧
  s.readU64 (AccountView.keyPtr a + 8) = 0xc0c2fd5504d4da35 ∧
  s.readU64 (AccountView.keyPtr a + 16) = 0xa57556218fc624c1 ∧
  s.readU64 (AccountView.keyPtr a + 24) = 0x000000085fcbbadb

def Directory (s : SvmState) (p : Ptr) : Prop :=
  s.readU16 p = 2 ∧ s.readU16 (p + 2) = 6 ∧ s.readU16 (p + 4) = 298 ∧
  s.readU16 (p + 6) = 0 ∧ s.readU16 (p + 40) = 256

def Native (s : SvmState) (p : Ptr) : Prop :=
  s.readU64 (p + 8) = 0xb571ea2fec0d9206 ∧ s.readU64 (p + 16) = 0x03a92d744d8123b7 ∧
  s.readU64 (p + 24) = 0x565d79db5fe7831c ∧ s.readU64 (p + 32) = 0x000000208047758e

def Current (s : SvmState) (p program size : Ptr) : Prop :=
  let target := 300 + 33 * (s.readU16 (p + 298)).toUInt64
  target + 36 ≤ size ∧ readPubkey s (p + target) = readPubkey s program ∧
  target + 36 + (s.readU16 (p + target + 32)).toUInt64 = size ∧
  s.readU16 (p + (size - 2)) = 1

def LocalSlices (s : SvmState) (p : Ptr) (sig key : UInt16) : Prop :=
  s.readU16 p = sig ∧ s.readU16 (p + 2) = 65535 ∧
  s.readU16 (p + 4) = key ∧ s.readU16 (p + 6) = 65535 ∧
  s.readU16 (p + 8) = 224 ∧ s.readU16 (p + 10) = 32 ∧ s.readU16 (p + 12) = 65535

def SamePoint (s : SvmState) (p q : Ptr) : Prop :=
  (s.readU64 (q + 32) = 2 ∨ s.readU64 (q + 32) = 3) ∧
  (s.readU8 p).toUInt64 = s.readU64 (q + 32) ∧
  readPubkey s (p + 1) = readPubkey s q

def Payload (s : SvmState) (p credential sensor digest : Ptr) : Prop :=
  s.readU16 p = 2 ∧ LocalSlices s (p + 2) 63 30 ∧ LocalSlices s (p + 16) 160 127 ∧
  SamePoint s (p + 30) credential ∧ SamePoint s (p + 127) sensor ∧
  readPubkey s (p + 224) = readPubkey s digest

def Transcript (s : SvmState) (instructions : AccountView)
    (program credential sensor digest : Ptr) : Prop :=
  let size := s.readU64 (instructions + ABI.accDataLenOffset)
  let base := AccountView.dataPtr instructions
  Sysvar s instructions ∧ 336 ≤ size ∧ Directory s base ∧ Native s base ∧
  Current s base program size ∧ Payload s (base + 42) credential sensor digest

private theorem keyOK (a b : Ptr) (e : UInt64) (u : Unit) (x y : SvmState) :
    requireKeyEq a b e x = .ok u y ↔ readPubkey x a = readPubkey x b ∧ y = x :=
  requireKeyEq_ok_iff ..

private theorem ndOK (a : AccountView) (e : UInt64) (u : Unit) (x y : SvmState) :
    AccountView.requireNonDup a e x = .ok u y ↔ x.mem a = ABI.nonDupMarker ∧ y = x :=
  requireNonDup_ok_iff ..

theorem sysvarIff (u : Unit) :
    sysvar instructions s = .ok u t ↔ Sysvar s instructions ∧ t = s := by
  simp only [sysvar,bind_ok_iff,ndOK,loadU64_ok_iff,UInt64.add_zero,require_ok_iff,
    Bool.and_eq_true,beq_iff_eq,Sysvar]
  constructor
  · rintro ⟨_,_,⟨nd,rfl⟩,_,_,⟨rfl,rfl⟩,_,_,⟨rfl,rfl⟩,_,_,⟨rfl,rfl⟩,_,_,⟨rfl,rfl⟩,ok,rfl⟩
    exact ⟨⟨nd,by simpa only [and_assoc] using ok⟩,rfl⟩
  · rintro ⟨⟨nd,ok⟩,rfl⟩
    exact ⟨(),_,⟨nd,rfl⟩,_,_,⟨rfl,rfl⟩,_,_,⟨rfl,rfl⟩,_,_,⟨rfl,rfl⟩,_,_,⟨rfl,rfl⟩,
      by simpa only [and_assoc] using ok,rfl⟩

theorem directoryIff (u : Unit) :
    directory p s = .ok u t ↔ Directory s p ∧ t = s := by
  simp only [directory,loadU16,rawLoadU16,bind,SolanaM.bind,require_ok_iff,
    Bool.and_eq_true,beq_iff_eq,UInt64.add_zero,Directory,and_assoc]

theorem nativeIff (u : Unit) :
    native p s = .ok u t ↔ Native s p ∧ t = s := by
  simp only [native,loadU64,rawLoadU64,bind,SolanaM.bind,require_ok_iff,
    Bool.and_eq_true,beq_iff_eq,Native,and_assoc]

theorem currentIff (u : Unit) :
    current p program size s = .ok u t ↔ Current s p program size ∧ t = s := by
  simp only [current,bind_ok_iff,loadU16_ok_iff,keyOK,require_ok_iff,decide_eq_true_eq,
    beq_iff_eq,Current]
  constructor
  · rintro ⟨_,_,⟨rfl,rfl⟩,_,_,⟨lo,rfl⟩,_,_,⟨id,rfl⟩,_,_,⟨rfl,rfl⟩,_,_,⟨endIx,rfl⟩,
      _,_,⟨rfl,rfl⟩,index,rfl⟩
    exact ⟨⟨lo,id,endIx,index⟩,rfl⟩
  · rintro ⟨⟨lo,id,endIx,index⟩,rfl⟩
    exact ⟨_,_,⟨rfl,rfl⟩,(),_,⟨lo,rfl⟩,(),_,⟨id,rfl⟩,_,_,⟨rfl,rfl⟩,(),_,⟨endIx,rfl⟩,
      _,_,⟨rfl,rfl⟩,index,rfl⟩

theorem offsetsIff (u : Unit) :
    offsets p sig key s = .ok u t ↔ LocalSlices s p sig key ∧ t = s := by
  simp only [offsets,loadU16,rawLoadU16,bind,SolanaM.bind,require_ok_iff,
    Bool.and_eq_true,beq_iff_eq,UInt64.add_zero,LocalSlices,and_assoc]

theorem compressedIff (u : Unit) :
    compressed p q s = .ok u t ↔ SamePoint s p q ∧ t = s := by
  simp only [compressed,bind_ok_iff,loadU8_ok_iff,loadU64_ok_iff,keyOK,require_ok_iff,
    Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,UInt64.add_zero,SamePoint]
  constructor
  · rintro ⟨_,_,⟨rfl,rfl⟩,_,_,⟨rfl,rfl⟩,_,_,⟨⟨valid,same⟩,rfl⟩,x,rfl⟩
    exact ⟨⟨valid,same,x⟩,rfl⟩
  · rintro ⟨⟨valid,same,x⟩,rfl⟩
    exact ⟨_,_,⟨rfl,rfl⟩,_,_,⟨rfl,rfl⟩,(),_,⟨⟨valid,same⟩,rfl⟩,x,rfl⟩

theorem payloadIff (u : Unit) :
    payload p credential sensor digest s = .ok u t ↔ Payload s p credential sensor digest ∧ t = s := by
  simp only [payload,bind_ok_iff,loadU16_ok_iff,keyOK,require_ok_iff,offsetsIff,compressedIff,
    beq_iff_eq,UInt64.add_zero,Payload]
  constructor
  · rintro ⟨_,_,⟨rfl,rfl⟩,_,_,⟨n,rfl⟩,_,_,⟨a,rfl⟩,_,_,⟨b,rfl⟩,
      _,_,⟨c,rfl⟩,_,_,⟨d,rfl⟩,h,rfl⟩
    exact ⟨⟨n,a,b,c,d,h⟩,rfl⟩
  · rintro ⟨⟨n,a,b,c,d,h⟩,rfl⟩
    exact ⟨_,_,⟨rfl,rfl⟩,(),_,⟨n,rfl⟩,(),_,⟨a,rfl⟩,(),_,⟨b,rfl⟩,(),_,⟨c,rfl⟩,(),_,⟨d,rfl⟩,h,rfl⟩

theorem checkIff (u : Unit) :
    check instructions program credential sensor digest s = .ok u t ↔
      Transcript s instructions program credential sensor digest ∧ t = s := by
  simp only [check,bind_ok_iff,sysvarIff,AccountView.dataLen,rawLoadU64_ok_iff,
    require_ok_iff,decide_eq_true_eq,directoryIff,nativeIff,currentIff,payloadIff,Transcript]
  constructor
  · rintro ⟨_,_,⟨id,rfl⟩,_,_,⟨rfl,rfl⟩,_,_,⟨lo,rfl⟩,_,_,⟨header,rfl⟩,
      _,_,⟨pre,rfl⟩,_,_,⟨call,rfl⟩,payloadOK,rfl⟩
    exact ⟨⟨id,lo,header,pre,call,payloadOK⟩,rfl⟩
  · rintro ⟨⟨id,lo,header,pre,call,payloadOK⟩,rfl⟩
    exact ⟨(),_,⟨id,rfl⟩,_,_,⟨rfl,rfl⟩,(),_,⟨lo,rfl⟩,(),_,⟨header,rfl⟩,
      (),_,⟨pre,rfl⟩,(),_,⟨call,rfl⟩,payloadOK,rfl⟩

/-- A 64-byte signature is represented by two adjacent byte strings. -/
def signatureAt (s : SvmState) (p : Ptr) : Pubkey × Pubkey :=
  (readPubkey s p, readPubkey s (p + 32))

-- V takes a compressed point tag and X coordinate, message, and signature.
-- The runtime assumption is indexed by the native instruction's *own*
-- offsets. It mentions neither registered point nor the expected digest.
abbrev Verification := UInt64 → Pubkey → Pubkey → (Pubkey × Pubkey) → Prop

def NativeAccepted (s : SvmState) (instructions : AccountView) (V : Verification) : Prop :=
  let base := AccountView.dataPtr instructions
  let msg := base + 42
  Sysvar s instructions → Directory s base → Native s base → s.readU16 msg = 2 →
    ∀ entry sigOff keyOff, (entry = msg + 2 ∨ entry = msg + 16) →
      LocalSlices s entry sigOff keyOff →
      V (s.readU8 (msg + keyOff.toUInt64)).toUInt64
        (readPubkey s (msg + keyOff.toUInt64 + 1)) (readPubkey s (msg + 224))
        (signatureAt s (msg + sigOff.toUInt64))

/-- On a runtime that delivers the authentic sysvar and executes the
    native verifier, both registered points have verified signatures on
    exactly the application's expected digest. This does not prove the
    keys have different owners or that the signed measurement is true. -/
theorem verifiedBoth {V : Verification}
    (precompile : NativeAccepted s instructions V)
    (ok : check instructions program credential sensor digest s = .ok () t) :
    let msg := AccountView.dataPtr instructions + 42
    V (s.readU64 (credential + 32)) (readPubkey s credential) (readPubkey s digest)
      (signatureAt s (msg + 63)) ∧
    V (s.readU64 (sensor + 32)) (readPubkey s sensor) (readPubkey s digest)
      (signatureAt s (msg + 160)) := by
  obtain ⟨⟨id,_,dir,pre,_,header,one,two,a,b,hash⟩,_⟩ := (checkIff ()).mp ok
  have valid := precompile id dir pre header
  have first := valid _ _ _ (.inl rfl) one
  have second := valid _ _ _ (.inr rfl) two
  dsimp only
  rw [← a.2.1,← a.2.2,← b.2.1,← b.2.2,← hash]
  exact ⟨first,second⟩

end Foundra.AuraProvenanceTouch
