import Foundra.AuraProvenance
import Foundra.AuraObserveSequence
import Foundra.AuraObserveFreeze

/-! V9 retains the verified V8 settlement wire. The old single-wallet
    post instruction cannot reach the observation writer. -/
set_option warningAsError true
open LeanSVM LeanSVM.Verify
namespace Foundra.AuraProvenance.Wire
open AuraObserveMarket.Wire
open AuraObserveMarket (finalize release)

variable {s : SvmState} {side : UInt64}

private theorem cursor {p : AccountView} {size : UInt64}
    (full : s.readU8 p = ABI.nonDupMarker)
    (len : s.readU64 (p + ABI.accDataLenOffset) = size) :
    AccountView.nextCursor p s = .ok (p + stride size) s := by
  apply (nextCursor_ok_iff ..).mpr
  refine ⟨rfl,?_⟩
  rw [full,len,ite_eq_left (by simp)]

private theorem parseTwo {other : AccountView} {after length : UInt64}
    (count : s.readU64 input = 2)
    (first : AccountView.nextCursor (Input.firstAccount input) s = .ok other s)
    (second : AccountView.nextCursor other s = .ok after s)
    (len : s.readU64 after = length) :
    Input.parse2 input s = .ok (record,other,⟨after+8,length⟩,after+8+length) s := by
  have accounts : Input.numAccounts input s = .ok 2 s := by
    simp only [Input.numAccounts,rawLoadU64,count]
  have skip : Input.skipAccounts after (2-2) s = .ok after s := by
    rw [Input.skipAccounts,dite_eq_left (by decide)]
    rfl
  have enough : SolanaM.require (decide ((2 : UInt64) >= 2)) Err.notEnoughAccountKeys s =
      .ok () s := by rfl
  simp only [Input.parse2,bind,SolanaM.bind,accounts,enough,first,second,skip,rawLoadU64,len]
  <;> rfl

theorem finalizeEntry (h : Finalize s) :
    entrypoint input s = finalize record wallet finalProgram s := by
  have accounts : Input.numAccounts input s = .ok 2 s := by
    simp only [Input.numAccounts,rawLoadU64,h.count]
  have parse : Input.parse2 input s = .ok (record,wallet,⟨finalCommand,8⟩,finalProgram) s :=
    parseTwo h.count (cursor h.first h.size) (cursor h.source h.eventSize) h.len
  have op : loadU64 finalCommand 0 s = .ok 3 s := by
    simp only [loadU64,rawLoadU64,UInt64.add_zero,h.op]
  simp only [entrypoint,bind,SolanaM.bind,accounts,parse,SolanaM.require,
    show ((2 : UInt64) == 1) = false by decide,
    show ((2 : UInt64) == 6) = false by decide, show ((2 : UInt64) == 4) = false by decide, show ((2 : UInt64) == 3) = false by decide,
    show ((8 : UInt64) == 344) = false by decide, show ((8 : UInt64) == 88) = false by decide,
    show ((8 : UInt64) == 64) = false by decide, Bool.false_eq_true,
    beq_self_eq_true,↓reduceIte,SolanaM.pure,op]
  <;> rfl

theorem releaseEntry (h : Release s side) :
    entrypoint input s = release record wallet event releaseProgram side s := by
  have accounts : Input.numAccounts input s = .ok 3 s := by
    simp only [Input.numAccounts,rawLoadU64,h.count]
  have first : AccountView.nextCursor (Input.firstAccount input) s = .ok wallet s :=
    cursor h.first h.size
  have second : AccountView.nextCursor wallet s = .ok event s :=
    cursor h.recipient h.zero
  have third : AccountView.nextCursor event s = .ok releaseLength s :=
    cursor h.source h.eventSize
  have skip : Input.skipAccounts releaseLength (3-3) s = .ok releaseLength s := by
    rw [Input.skipAccounts,dite_eq_left (by decide)]
    rfl
  have enough : SolanaM.require (decide ((3 : UInt64) >= 3)) Err.notEnoughAccountKeys s =
      .ok () s := by rfl
  have parse : Input.parse3 input s =
      .ok (record,wallet,event,⟨releaseCommand,16⟩,releaseProgram) s := by
    simp only [Input.parse3,bind,SolanaM.bind,accounts,enough,first,second,third,skip,rawLoadU64,h.len]
    <;> rfl
  have op : loadU64 releaseCommand 0 s = .ok 6 s := by
    simp only [loadU64,rawLoadU64,UInt64.add_zero,h.op]
  have select : loadU64 releaseCommand 8 s = .ok side s := by
    simp only [loadU64,rawLoadU64,h.selection]
  simp only [entrypoint,bind,SolanaM.bind,accounts,parse,SolanaM.require,
    show ((3 : UInt64) == 6) = false by decide, show ((3 : UInt64) == 4) = false by decide, Bool.false_eq_true,
    beq_self_eq_true,↓reduceIte,SolanaM.pure,op,select]
  <;> rfl

theorem finalizeEq (wire : Finalize s) :
    entrypoint input s = AuraObserveMarket.entrypoint input s :=
  (finalizeEntry wire).trans wire.entry.symm

theorem releaseEq (wire : Release s side) :
    entrypoint input s = AuraObserveMarket.entrypoint input s :=
  (releaseEntry wire).trans wire.entry.symm

theorem submitEntry {a b c d ptr prog : Ptr}
    (count : s.readU64 input = 4)
    (parse : Input.parse4 input s = .ok (a,b,c,d,⟨ptr,160⟩,prog) s) :
    entrypoint input s = submit a b c d ptr prog s := by
  have n : Input.numAccounts input s = .ok 4 s := by
    simp only [Input.numAccounts,rawLoadU64,count]
  simp only [entrypoint,bind,SolanaM.bind,n,parse,SolanaM.require,
    show ((4:UInt64) == 6) = false by decide, show ((160:UInt64) == 128) = false by decide,
    Bool.false_eq_true,beq_self_eq_true,↓reduceIte,SolanaM.pure]

theorem admitEntry {a b c d ptr prog : Ptr}
    (count : s.readU64 input = 4)
    (parse : Input.parse4 input s = .ok (a,b,c,d,⟨ptr,128⟩,prog) s) :
    entrypoint input s = admit a b c d ptr prog s := by
  have n : Input.numAccounts input s = .ok 4 s := by
    simp only [Input.numAccounts,rawLoadU64,count]
  simp only [entrypoint,bind,SolanaM.bind,n,parse,
    show ((4:UInt64) == 6) = false by decide,Bool.false_eq_true,beq_self_eq_true,↓reduceIte]

/-- The old two-account wire is now advisory only. Even a legitimate
    V8 wallet cannot post a V9 observation without its two P-256 proofs.
    A V8 event has size 672 while advisory posts require 1184 bytes. -/
theorem legacyOnlyAdvisory {a b ptr prog : Ptr}
    (count : s.readU64 input = 2)
    (parse : Input.parse2 input s = .ok (a,b,⟨ptr,64⟩,prog) s) :
    entrypoint input s = AuraObserveMarket.attest a b ⟨ptr,64⟩ prog s := by
  have n : Input.numAccounts input s = .ok 2 s := by
    simp only [Input.numAccounts,rawLoadU64,count]
  simp only [entrypoint,bind,SolanaM.bind,n,parse,SolanaM.require,
    show ((2:UInt64) == 6) = false by decide, show ((2:UInt64) == 4) = false by decide,
    show ((2:UInt64) == 3) = false by decide, show ((2:UInt64) == 1) = false by decide,
    show ((64:UInt64) == 344) = false by decide, show ((64:UInt64) == 88) = false by decide,
    Bool.false_eq_true,beq_self_eq_true,↓reduceIte,SolanaM.pure]

theorem legacyRejected {a b ptr prog : Ptr}
    (count : s.readU64 input = 2)
    (parse : Input.parse2 input s = .ok (a,b,⟨ptr,64⟩,prog) s)
    (eventSize : s.readU64 (a + ABI.accDataLenOffset) = 672) (t : SvmState) :
    entrypoint input s ≠ .ok () t := by
  rw [legacyOnlyAdvisory count parse]
  intro ok
  obtain ⟨_,_,owned,_⟩ := (bind_ok_iff ..).mp ok
  obtain ⟨_,_,header,_⟩ := (bind_ok_iff ..).mp owned
  obtain ⟨_,_,nd,rest⟩ := (bind_ok_iff ..).mp header
  obtain ⟨_,_,key,rest⟩ := (bind_ok_iff ..).mp rest
  obtain ⟨_,_,len,valid⟩ := (bind_ok_iff ..).mp rest
  have h := ((require_ok_iff ..).mp valid).1
  have eq := (rawLoadU64_ok_iff ..).mp len
  rw [eq.1, ((requireKeyEq_ok_iff ..).mp key).2,
    ((requireNonDup_ok_iff ..).mp nd).2,eventSize] at h
  contradiction

end Foundra.AuraProvenance.Wire
