import Foundra.AuraEarned
import LeanSVM.Verify.Pure
import LeanSVM.Verify.Footprint

set_option warningAsError true

open LeanSVM LeanSVM.Verify
namespace Foundra.AuraEarned

-- Follow the native memset byte loop, including previously dirty memory.
private theorem fillBytes {d len x : Ptr} (bound : d.toNat + len.toNat ≤ 2^64)
    (inside : x.toNat < d.toNat + len.toNat) :
    ∀ n ≤ len.toNat, ∀ s : SvmState, (sysMemset.loop d 0 len n s).mem x =
      if d.toNat + (len.toNat - n) ≤ x.toNat then 0 else s.mem x := by
  intro n
  induction n with
  | zero =>
    intro h s
    rw [sysMemset.loop, ite_eq_right (by omega)]
  | succ n ih =>
    intro h s
    rw [sysMemset.loop, ih (by omega)]
    have step : (len.toNat - (n + 1)).toUInt64.toNat = len.toNat - (n + 1) := by
      rw [Nat.toUInt64, UInt64.toNat_ofNat_of_lt' (by change _ < 2^64; omega)]
    have addr := u64_add_toNat_noWrap (a := d) (b := (len.toNat - (n + 1)).toUInt64)
      (by omega)
    split
    · rw [ite_eq_left (by omega)]
    · split
      · have he : x = d + (len.toNat - (n + 1)).toUInt64 := by
          apply UInt64.toNat_inj.mp
          omega
        rw [he, mem_writeU8_same]
        rfl
      · apply mem_writeU8_ne
        intro e
        rw [← e] at addr
        omega

private theorem zeroWord {s t : SvmState} {d q len : Ptr} {u : Unit}
    (bound : d.toNat + len.toNat ≤ 2^64)
    (inside : d.toNat ≤ q.toNat ∧ q.toNat + 8 ≤ d.toNat + len.toNat)
    (ok : memset d 0 len s = .ok u t) :
    t.readU64 q = 0 := by
  unfold memset sysMemset at ok
  cases ok
  let blank : SvmState := { s with mem := fun _ => 0 }
  suffices h : (sysMemset.loop d 0 len len.toNat s).readU64 q = blank.readU64 q by
    rw [h]
    simp only [blank, SvmState.readU64, SvmState.readU32]
    decide
  apply readU64_eq_of_memEqRange (by omega)
  intro x hx
  unfold inSpan at hx
  have eight : (8 : UInt64).toNat = 8 := rfl
  rw [fillBytes bound (by omega) _ (Nat.le_refl _) _, ite_eq_left (by omega)]

-- A successful snapshot copy only writes its destination span.
private theorem copyWrites {dst src len : Ptr} (fits : dst.toNat + len.toNat ≤ 2^64) :
    WritesWithin (inSpan dst len) (memcpy dst src len) := by
  intro s u t h x hx
  unfold memcpy sysMemcpy at h
  split at h
  · contradiction
  cases h
  suffices loop : ∀ n : Nat, n ≤ len.toNat → ∀ st : SvmState,
      (sysMemcpy.loop dst src len n st).mem x = st.mem x from
    loop len.toNat (Nat.le_refl _) s
  intro n hn
  induction n with
  | zero => intro st; rfl
  | succ n ih =>
    intro st
    rw [sysMemcpy.loop, ih (by omega)]
    apply mem_writeU8_outside
    have one : (1 : UInt64).toNat = 1 := rfl
    have step : (len.toNat - (n + 1)).toUInt64.toNat = len.toNat - (n + 1) := by
      rw [Nat.toUInt64, UInt64.toNat_ofNat_of_lt' (by change _ < 2^64; omega)]
    unfold inSpan at hx ⊢
    rw [u64_add_toNat_noWrap (a := dst) (by omega)]
    omega

private theorem persistWord {d q board digest snapshot : Ptr} {s t u v : SvmState}
    {a b c : Unit} (bound : d.toNat + 5000 ≤ 2^64)
    (identity : pubkeyCopy (d + boardOffset) board s = .ok a t)
    (proposal : pubkeyCopy (d + proposalOffset) digest t = .ok b u)
    (freeze : memcpy (d + snapshotOffset) snapshot AuraCouncil.boardSize u = .ok c v)
    (apart : q.toNat + 8 ≤ d.toNat + 40 ∨
      (d.toNat + 104 ≤ q.toNat ∧ q.toNat + 8 ≤ d.toNat + 552)) :
    v.readU64 q = s.readU64 q := by
  have h40 : boardOffset.toNat = 40 := rfl
  have h72 : proposalOffset.toNat = 72 := rfl
  have h552 : snapshotOffset.toNat = 552 := rfl
  have h4448 : AuraCouncil.boardSize.toNat = 4448 := rfl
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have h32 : (32 : UInt64).toNat = 32 := rfl
  have bk := u64_add_toNat_noWrap (a := d) (b := boardOffset) (by omega)
  have prop := u64_add_toNat_noWrap (a := d) (b := proposalOffset) (by omega)
  have snap := u64_add_toNat_noWrap (a := d) (b := snapshotOffset) (by omega)
  have safe : q.toNat + 8 ≤ 2 ^ 64 := by omega
  rw [WritesWithin.readU64_disjoint_span (copyWrites (by omega)) freeze safe
    (by unfold spansDisjoint; omega)]
  rw [WritesWithin.readU64_disjoint_span (WritesWithin.pubkeyCopy _ _ (by omega)) proposal safe
    (by unfold spansDisjoint; omega)]
  exact WritesWithin.readU64_disjoint_span (WritesWithin.pubkeyCopy _ _ (by omega)) identity safe
    (by unfold spansDisjoint; omega)

private theorem freshRecord {d board digest snapshot : Ptr} {s t u v w z : SvmState}
    {a b c e f : Unit} (bound : d.toNat + 5000 ≤ 2^64)
    (fill : memset d 0 recordSize s = .ok a t)
    (version : storeU64 d 0 1 t = .ok b u)
    (identity : pubkeyCopy (d + boardOffset) board u = .ok c v)
    (proposal : pubkeyCopy (d + proposalOffset) digest v = .ok e w)
    (freeze : memcpy (d + snapshotOffset) snapshot AuraCouncil.boardSize w = .ok f z) :
    z.readU64 d = 1 ∧ z.readU64 (d + issuedOffset) = 0 ∧
    z.readU64 (d + yesOffset) = 0 ∧ z.readU64 (d + noOffset) = 0 ∧
    z.readU64 (d + verdictOffset) = 0 ∧
    ∀ j : UInt64, j < 8 → z.readU64 (jobPtr d j) = 0 := by
  rw [storeU64_ok_iff, UInt64.add_zero] at version
  subst u
  have zero : ∀ q : Ptr, d.toNat + 8 ≤ q.toNat →
      (q.toNat + 8 ≤ d.toNat + 40 ∨
        (d.toNat + 104 ≤ q.toNat ∧ q.toNat + 8 ≤ d.toNat + 552)) →
      z.readU64 q = 0 := by
    intro q lower apart
    have h8 : (8 : UInt64).toNat = 8 := rfl
    have h5000 : recordSize.toNat = 5000 := rfl
    rw [persistWord bound identity proposal freeze apart,
        readU64_writeU64_disjoint_span _ _ _ _ (by omega) (by omega)
          (by unfold spansDisjoint; omega)]
    exact zeroWord (by omega) (by omega) fill
  have small : ∀ offset : UInt64, 8 ≤ offset.toNat → offset.toNat ≤ 32 →
      z.readU64 (d + offset) = 0 := by
    intro offset lo hi
    have fits := u64_add_toNat_noWrap (a := d) (b := offset) (by omega)
    exact zero _ (by omega) (by omega)
  refine ⟨?_, small _ (by decide) (by decide), small _ (by decide) (by decide),
    small _ (by decide) (by decide), small _ (by decide) (by decide), ?_⟩
  · rw [persistWord bound identity proposal freeze (by omega), readU64_writeU64_same']
  · intro j hj
    have j8 : j.toNat < 8 := UInt64.lt_iff_toNat_lt.mp hj
    have job : (jobPtr d j).toNat = d.toNat + 104 + j.toNat * 56 := by
      rw [jobPtr, UInt64.toNat_add, UInt64.toNat_add, UInt64.toNat_mul]
      change ((d.toNat + 104) % 2^64 + j.toNat * 56 % 2^64) % 2^64 = _
      rw [Nat.mod_eq_of_lt (show d.toNat + 104 < 2^64 by omega),
        Nat.mod_eq_of_lt (show j.toNat * 56 < 2^64 by omega), Nat.mod_eq_of_lt (by omega)]
    exact zero _ (by omega) (by omega)

private theorem recordPure (account program : Ptr) :
    PureM (PercolatorVote.checkSized account program recordSize) := by
  unfold PercolatorVote.checkSized
  exact PureM.bind (PureM.requireNonDup account PercolatorVote.GErr.aliased) fun _ =>
    PureM.bind (PureM.isWritable _) fun _ => PureM.bind (PureM.require _ _) fun _ =>
    PureM.bind (PureM.pubkeyEq _ _) fun _ => PureM.bind (PureM.require _ _) fun _ =>
    PureM.bind (PureM.dataLen _) fun _ => PureM.require _ _

private theorem skipCheck {guard : SolanaM Unit} (noWrite : PureM guard)
    {next : Unit → SolanaM Unit} {s t : SvmState} (ok : (guard >>= next) s = .ok () t) :
    next () s = .ok () t := by
  obtain ⟨⟨⟩, _, checked, continued⟩ := (bind_ok_iff ..).mp ok
  rwa [noWrite.eq_state checked] at continued

/-- Successful initialization always installs the empty ledger, including
    when every byte following the uninitialized version word was dirty. -/
theorem initEffect {input data ix account board program : Ptr} {s t : SvmState}
    (parse : Input.parse2 input s = .ok (account,board,(⟨ix,64⟩ : LeanSVM.ByteSlice),program) s)
    (layout : data = AccountView.dataPtr account)
    (bound : data.toNat + 5000 ≤ 2^64)
    (init : s.readU64 data = 0) (ok : entrypoint input s = .ok () t) :
    t.readU64 data = 1 ∧ t.readU64 (data + issuedOffset) = 0 ∧
    t.readU64 (data + yesOffset) = 0 ∧ t.readU64 (data + noOffset) = 0 ∧
    t.readU64 (data + verdictOffset) = 0 ∧
    ∀ j : UInt64, j < 8 → t.readU64 (jobPtr data j) = 0 := by
  unfold entrypoint at ok
  obtain ⟨_,_,count,ok⟩ := (bind_ok_iff ..).mp ok
  rw [(PureM.numAccounts _).eq_state count] at ok
  have pair := skipCheck (PureM.require _ _) ok
  obtain ⟨_,_,parsed,step⟩ := (bind_ok_iff ..).mp pair
  rw [parse] at parsed
  cases parsed
  dsimp only at step
  rw [← layout] at step
  have sized := skipCheck (PureM.require _ _) step
  have checked := skipCheck (recordPure account program) sized
  simp only [bind_ok_iff, loadU64_ok_iff, UInt64.add_zero] at checked
  obtain ⟨_,_,⟨rfl,rfl⟩,_,_,⟨rfl,rfl⟩,_,_,⟨rfl,rfl⟩,_,_,⟨rfl,rfl⟩,_,_,⟨rfl,rfl⟩,branch⟩ := checked
  rw [init] at branch
  split at branch
  · simp only [bind_ok_iff] at branch
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,fill,_,_,store,_,_,identity,
      _,_,proposal,freeze⟩ := branch
    exact freshRecord bound fill store identity proposal freeze
  · simp only [bind_ok_iff, require_ok_iff] at branch
    obtain ⟨_,_,⟨impossible,_⟩,_⟩ := branch
    contradiction

end Foundra.AuraEarned
