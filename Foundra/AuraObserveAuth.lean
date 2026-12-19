import Foundra.AuraObservePost
import LeanSVM.Verify.Pure

/-! Authorization and availability of one V8 observation under Solana
    signer semantics. The event is the first account. The proofs concern
    which key can record which row, independent of the truth of its score. -/
set_option warningAsError true
open LeanSVM LeanSVM.Verify
namespace Foundra.AuraObservePost.Auth

variable {s t : SvmState} {event signer : AccountView} {program : Ptr}
    {ix : LeanSVM.ByteSlice}

abbrev seat (s : SvmState) (ix : LeanSVM.ByteSlice) := s.readU64 (ix.ptr + 8)

structure Eligible (s : SvmState) (event signer : AccountView) (ix : LeanSVM.ByteSlice)
    (program : Ptr) : Prop where
  owned : PublicMarket.writableOwned event program recordSize s = .ok () s
  distinct : s.mem signer = ABI.nonDupMarker
  signed : s.readU8 (signer + ABI.accIsSignerOffset) ≠ 0
  len : ix.len = 64
  opcode : s.readU64 ix.ptr = 9
  range : seat s ix < 9
  registered : s.readU64 (AccountView.dataPtr event) = version
  unsealed : s.readU64 (AccountView.dataPtr event + 8) = 0
  observer : readPubkey s (AccountView.keyPtr signer) =
    readPubkey s (keyAt (AccountView.dataPtr event) (seat s ix))
  terms : readPubkey s (ix.ptr + 16) = readPubkey s (AccountView.dataPtr event + 16)
  fresh : s.readU64 (rowAt (AccountView.dataPtr event) (seat s ix)) = 0
  cutoff : s.readU64 (AccountView.dataPtr event + 80) ≤ s.slot

def written (u : SvmState) (row a b slot : UInt64) : SvmState :=
  (((u.writeU64 (row + 8) a).writeU64 (row + 16) b).writeU64
    (row + 24) slot).writeU64 row (AuraTruthRule.decideResult 1 a b)

private theorem ownedPure (record : AccountView) (program : Ptr) :
    PureM (PublicMarket.writableOwned record program recordSize) := by
  unfold PublicMarket.writableOwned ForecastMarket.requireOwnedAccount
  exact PureM.bind (PureM.bind (PureM.requireNonDup _ _) fun _ =>
    PureM.bind (PureM.requireKeyEq _ _ _) fun _ =>
    PureM.bind (PureM.dataLen _) fun _ => PureM.require _ _)
    fun _ => PureM.requireWritable _ _

private theorem ndOK (a : AccountView) (e : UInt64) (u : Unit) (x y : SvmState) :
    AccountView.requireNonDup a e x = .ok u y ↔ x.mem a = ABI.nonDupMarker ∧ y = x :=
  requireNonDup_ok_iff ..

private theorem sigOK (a : AccountView) (e : UInt64) (u : Unit) (x y : SvmState) :
    AccountView.requireSigner a e x = .ok u y ↔ x.readU8 (a + ABI.accIsSignerOffset) ≠ 0 ∧ y = x :=
  requireSigner_ok_iff ..

private theorem keyOK (a b : Ptr) (e : UInt64) (u : Unit) (x y : SvmState) :
    requireKeyEq a b e x = .ok u y ↔ readPubkey x a = readPubkey x b ∧ y = x :=
  requireKeyEq_ok_iff ..

/-- Factor the long instruction for proofs without changing the handler. -/
private def enter (event signer : AccountView) (ix : LeanSVM.ByteSlice) (program : Ptr)
    (k : UInt64 → SolanaM Unit) : SolanaM Unit := do
  PublicMarket.writableOwned event program recordSize
  AccountView.requireNonDup signer
  AccountView.requireSigner signer
  SolanaM.require (ix.len == 64) Err.invalidInstructionData
  let op ← loadU64 ix.ptr 0
  let i ← loadU64 ix.ptr 8
  SolanaM.require (op == 9 && i < 9) Err.invalidInstructionData
  k i

private def check (data signer ptr i : Ptr) (k : SolanaM Unit) : SolanaM Unit := do
  let current ← loadU64 data 0
  let sealed ← loadU64 data 8
  SolanaM.require (current == version && sealed == 0) Err.invalidAccountData
  requireKeyEq (AccountView.keyPtr signer) (keyAt data i) Err.invalidArgument
  requireKeyEq (ptr + 16) (data + 16) Err.invalidInstructionData
  let row := rowAt data i
  let status ← loadU64 row 0
  SolanaM.require (status == 0) Err.accountAlreadyInitialized
  k

private def store (data ptr row : Ptr) : SolanaM Unit := do
  let cutoff ← loadU64 data 80
  let a ← loadU64 ptr 48
  let b ← loadU64 ptr 56
  let now ← getClockSlot
  SolanaM.require (cutoff <= now) PositionTrading.outsideTradingWindow
  storeU64 row 8 a
  storeU64 row 16 b
  storeU64 row 24 now
  storeU64 row 0 (AuraTruthRule.decideResult 1 a b)

private theorem splitPublish :
    publish event signer ix program =
      enter event signer ix program (fun i => check (AccountView.dataPtr event) signer ix.ptr i
        (store (AccountView.dataPtr event) ix.ptr (rowAt (AccountView.dataPtr event) i))) := by
  rfl

private theorem enterIff (k : UInt64 → SolanaM Unit) :
    enter event signer ix program k s = .ok () t ↔
      PublicMarket.writableOwned event program recordSize s = .ok () s ∧
      s.mem signer = ABI.nonDupMarker ∧ s.readU8 (signer + ABI.accIsSignerOffset) ≠ 0 ∧
      ix.len = 64 ∧ s.readU64 ix.ptr = 9 ∧ seat s ix < 9 ∧
      k (seat s ix) s = .ok () t := by
  simp only [enter,bind_ok_iff,ndOK,sigOK,require_ok_iff,loadU64_ok_iff,
    Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,UInt64.add_zero]
  constructor
  · rintro ⟨_,w,owned,_,_,⟨nd,rfl⟩,_,_,⟨sig,rfl⟩,_,_,⟨len,rfl⟩,
      _,_,⟨rfl,rfl⟩,_,_,⟨rfl,rfl⟩,_,_,⟨⟨op,range⟩,rfl⟩,tail⟩
    have eq := (ownedPure _ _).eq_state owned
    subst eq
    exact ⟨owned,nd,sig,len,op,range,tail⟩
  · rintro ⟨owned,nd,sig,len,op,range,tail⟩
    exact ⟨(),_,owned,(),_,⟨nd,rfl⟩,(),_,⟨sig,rfl⟩,(),_,⟨len,rfl⟩,
      _,_,⟨rfl,rfl⟩,_,_,⟨rfl,rfl⟩,(),_,⟨⟨op,range⟩,rfl⟩,tail⟩

private theorem checkIff (data ptr i : Ptr) (k : SolanaM Unit) :
    check data signer ptr i k s = .ok () t ↔
      s.readU64 data = version ∧ s.readU64 (data + 8) = 0 ∧
      readPubkey s (AccountView.keyPtr signer) = readPubkey s (keyAt data i) ∧
      readPubkey s (ptr + 16) = readPubkey s (data + 16) ∧
      s.readU64 (rowAt data i) = 0 ∧ k s = .ok () t := by
  simp only [check,bind_ok_iff,require_ok_iff,loadU64_ok_iff,keyOK,
    Bool.and_eq_true,beq_iff_eq,UInt64.add_zero]
  constructor
  · rintro ⟨_,_,⟨rfl,rfl⟩,_,_,⟨rfl,rfl⟩,_,_,⟨⟨ver,sealed⟩,rfl⟩,_,_,⟨key,rfl⟩,
      _,_,⟨terms,rfl⟩,_,_,⟨rfl,rfl⟩,_,_,⟨fresh,rfl⟩,tail⟩
    exact ⟨ver,sealed,key,terms,fresh,tail⟩
  · rintro ⟨ver,sealed,key,terms,fresh,tail⟩
    exact ⟨_,_,⟨rfl,rfl⟩,_,_,⟨rfl,rfl⟩,(),_,⟨⟨ver,sealed⟩,rfl⟩,(),_,⟨key,rfl⟩,
      (),_,⟨terms,rfl⟩,_,_,⟨rfl,rfl⟩,(),_,⟨fresh,rfl⟩,tail⟩

private theorem storeIff (data ptr row : Ptr) (sp : s.stackSp = 0x200001000) :
    store data ptr row s = .ok () t ↔ s.readU64 (data + 80) ≤ s.slot ∧
      ∃ u, getClockSlot s = .ok s.slot u ∧
        t = written u row (s.readU64 (ptr + 48)) (s.readU64 (ptr + 56)) s.slot := by
  simp only [store,bind_ok_iff,require_ok_iff,loadU64_ok_iff,
    decide_eq_true_eq,UInt64.add_zero,storeU64_ok_iff]
  constructor
  · rintro ⟨_,_,⟨rfl,rfl⟩,_,_,⟨rfl,rfl⟩,_,_,⟨rfl,rfl⟩,now,u,clock,_,_,⟨time,rfl⟩,
      _,_,rfl,_,_,rfl,_,_,rfl,writes⟩
    have actual := (getClockSlot_ok_spec now _ _ (by rw [sp]; decide) (by rw [sp]; decide) clock).1
    subst now
    exact ⟨time,_,clock,writes⟩
  · rintro ⟨time,u,clock,writes⟩
    exact ⟨_,_,⟨rfl,rfl⟩,_,_,⟨rfl,rfl⟩,_,_,⟨rfl,rfl⟩,_,_,clock,(),_,⟨time,rfl⟩,
      (),_,rfl,(),_,rfl,(),_,rfl,writes⟩

theorem publishIff (sp : s.stackSp = 0x200001000) :
    publish event signer ix program s = .ok () t ↔
    Eligible s event signer ix program ∧
      ∃ u, getClockSlot s = .ok s.slot u ∧
        t = written u (rowAt (AccountView.dataPtr event) (seat s ix))
          (s.readU64 (ix.ptr + 48)) (s.readU64 (ix.ptr + 56)) s.slot := by
  rw [splitPublish,enterIff,checkIff,storeIff _ _ _ sp]
  constructor
  · rintro ⟨owned,nd,sig,len,op,range,ver,sealed,key,terms,fresh,time,effect⟩
    exact ⟨⟨owned,nd,sig,len,op,range,ver,sealed,key,terms,fresh,time⟩,effect⟩
  · rintro ⟨⟨owned,nd,sig,len,op,range,ver,sealed,key,terms,fresh,time⟩,effect⟩
    exact ⟨owned,nd,sig,len,op,range,ver,sealed,key,terms,fresh,time,effect⟩

/-- No deadline or other observer's participation is a precondition.
    This proves instruction availability given the inputs, leaving
    signature acquisition, fee payment and inclusion to the caller. -/
theorem available (sp : s.stackSp = 0x200001000)
    (h : Eligible s event signer ix program) : ∃ t, publish event signer ix program s = .ok () t := by
  obtain ⟨u,clock,_,_⟩ := getClockSlot_succeeds s (by rw [sp]; decide) (by rw [sp]; decide)
  exact ⟨_,(publishIff sp).mpr ⟨h,u,clock,rfl⟩⟩

theorem sealedRejects (sp : s.stackSp = 0x200001000)
    (sealed : s.readU64 (AccountView.dataPtr event + 8) ≠ 0) :
    publish event signer ix program s ≠ .ok () t :=
  fun ok => sealed ((publishIff sp).mp ok).1.unsealed

abbrev firstEvent : AccountView := 0x400000008
abbrev base := AccountView.dataPtr firstEvent
abbrev selected (s : SvmState) (ix : LeanSVM.ByteSlice) := rowAt base (seat s ix)

private theorem rowAddress {i : UInt64} (h : i < 9) :
    (rowAt base i).toNat = 17179869664 + i.toNat * 32 := by
  have hi : i.toNat < 9 := UInt64.lt_iff_toNat_lt.mp h
  unfold rowAt
  rw [UInt64.toNat_add,UInt64.toNat_mul,show (32:UInt64).toNat = 32 from rfl]
  have a : (base + 384).toNat = 17179869664 := rfl
  omega

private theorem rowFits (h : seat s ix < 9) :
    (selected s ix).toNat + 32 ≤ 2^64 := by
  have hi : (seat s ix).toNat < 9 := UInt64.lt_iff_toNat_lt.mp h
  unfold selected
  rw [rowAddress h]
  omega

private theorem offsets {row : Ptr} (bound : row.toNat + 32 ≤ 2^64) :
    (row + 8).toNat = row.toNat + 8 ∧ (row + 16).toNat = row.toNat + 16 ∧
    (row + 24).toNat = row.toNat + 24 := by
  simp only [UInt64.toNat_add,show (8:UInt64).toNat = 8 from rfl,
    show (16:UInt64).toNat = 16 from rfl,show (24:UInt64).toNat = 24 from rfl]
  omega

private theorem stored (u : SvmState) (row a b slot : UInt64) (bound : row.toNat + 32 ≤ 2^64) :
    let v := written u row a b slot
    v.readU64 row = AuraTruthRule.decideResult 1 a b ∧ v.readU64 (row + 8) = a ∧
    v.readU64 (row + 16) = b ∧ v.readU64 (row + 24) = slot := by
  have w8 : (8:UInt64).toNat = 8 := rfl
  obtain ⟨h8,h16,h24⟩ := offsets bound
  unfold written
  refine ⟨?_,?_,?_,?_⟩
  all_goals
    repeat first
      | rw [readU64_writeU64_same']
      | rw [readU64_writeU64_disjoint_span _ _ _ _ (by omega) (by omega)
          (by unfold spansDisjoint; omega)]

/-- Raw scores, real posting slot and normalized result belong to the
    same signed row. Only score ordering matters to the market. -/
theorem scoresStored (sp : s.stackSp = 0x200001000)
    (ok : publish firstEvent signer ix program s = .ok () t) :
    t.readU64 (selected s ix) =
      AuraTruthRule.decideResult 1 (s.readU64 (ix.ptr + 48)) (s.readU64 (ix.ptr + 56)) ∧
    t.readU64 (selected s ix + 8) = s.readU64 (ix.ptr + 48) ∧
    t.readU64 (selected s ix + 16) = s.readU64 (ix.ptr + 56) ∧
    t.readU64 (selected s ix + 24) = s.slot := by
  obtain ⟨h,u,_,rfl⟩ := (publishIff sp).mp ok
  exact stored u _ _ _ _ (rowFits h.range)

/-- Every account byte outside the selected 32-byte row is preserved. -/
theorem frame (sp : s.stackSp = 0x200001000)
    (ok : publish firstEvent signer ix program s = .ok () t)
    (x : UInt64) (lo : 0x400000000 ≤ x) (other : ¬ inSpan (selected s ix) 32 x) :
    t.mem x = s.mem x := by
  obtain ⟨h,u,clock,write⟩ := (publishIff sp).mp ok
  have bound := rowFits h.range
  have w8 : (8:UInt64).toNat = 8 := rfl
  obtain ⟨h8,h16,h24⟩ := offsets bound
  have clockFrame := (getClockSlot_ok_spec _ _ _ (by rw [sp]; decide) (by rw [sp]; decide) clock).2.2
  have kept : u.mem x = s.mem x := by
    apply clockFrame x
    rw [sp]
    have low : 17179869184 ≤ x.toNat := UInt64.le_iff_toNat_le.mp lo
    intro bad
    have limit : x.toNat < 8589938688 := bad.2
    omega
  rw [write]
  change (written u (selected s ix) _ _ _).mem x = _
  unfold written
  have w32 : (32:UInt64).toNat = 32 := rfl
  unfold inSpan at other
  repeat rw [mem_writeU64_outside_span _ _ _ _ (by omega) (by unfold inSpan; omega)]
  exact kept

theorem otherRow (sp : s.stackSp = 0x200001000)
    (ok : publish firstEvent signer ix program s = .ok () t)
    {j : UInt64} (valid : j < 9) (other : j ≠ seat s ix) :
    memEqRange t.mem s.mem (rowAt base j) 32 := by
  have h := ((publishIff sp).mp ok).1.range
  intro x hx
  have w32 : (32:UInt64).toNat = 32 := rfl
  unfold inSpan at hx
  rw [rowAddress valid] at hx
  apply frame sp ok
  · exact UInt64.le_iff_toNat_le.mpr (by change 17179869184 ≤ x.toNat; omega)
  · unfold inSpan selected
    rw [rowAddress h]
    have ne : j.toNat ≠ (seat s ix).toNat := fun eq => other (UInt64.toNat_inj.mp eq)
    omega

theorem noRewrite (sp : s.stackSp = 0x200001000)
    (ok : publish firstEvent signer ix program s = .ok () t)
    {u : SvmState} {nextIx : LeanSVM.ByteSlice}
    (nextSp : u.stackSp = 0x200001000)
    (same : seat u nextIx = seat s ix)
    (kept : u.readU64 (selected s ix) = t.readU64 (selected s ix))
    (nextSigner : AccountView) (nextProgram : Ptr) (post : SvmState) :
    publish firstEvent nextSigner nextIx nextProgram u ≠ .ok () post := by
  intro again
  have fresh := ((publishIff nextSp).mp again).1.fresh
  rw [same] at fresh
  change u.readU64 (selected s ix) = 0 at fresh
  rw [kept,(scoresStored sp ok).1,AuraTruthRule.decideResult] at fresh
  repeat' split at fresh
  all_goals contradiction

end Foundra.AuraObservePost.Auth
