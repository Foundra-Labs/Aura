import Foundra.AuraFive
import Foundra.AuraFiveGuardProof
import Foundra.AuraProvenanceWire

/-! On each supported settlement wire the same nine rows are audited
    before invoking any irreversible handler. Failure returns the initial
    state intact. Success is exactly the previous handler's execution. -/
set_option warningAsError true
open LeanSVM LeanSVM.Verify
namespace Foundra.AuraFive.Wire
open AuraObserveMarket.Wire
open AuraObserveMarket (rows finalize release)

variable {s t : SvmState} {side : UInt64}

theorem inspectStep {e : AccountView} (nd : s.readU8 e = ABI.nonDupMarker)
    (size : s.readU64 (e + ABI.accDataLenOffset) = 672) :
    inspectEvent e s = if Model.accepted (rows s e) then .ok () s else .err Err.invalidAccountData s := by
  have first : AccountView.requireNonDup e Err.invalidAccountData s = .ok () s :=
    (requireNonDup_ok_iff ..).mpr ⟨nd,rfl⟩
  have len : AccountView.dataLen e s = .ok 672 s := by
    simp only [AccountView.dataLen,rawLoadU64,size]
  simp only [inspectEvent,bind,SolanaM.bind,first,len,SolanaM.require,beq_self_eq_true,
    ↓reduceIte,SolanaM.pure,guardStep]
  <;> rfl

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
    entrypoint input s =
      if Model.accepted (rows s wallet) then finalize record wallet finalProgram s else .err Err.invalidAccountData s := by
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
  <;> rw [inspectStep h.source h.eventSize]
  <;> cases Model.accepted (rows s wallet) <;> rfl

theorem releaseEntry (h : Release s side) :
    entrypoint input s =
      if Model.accepted (rows s event) then release record wallet event releaseProgram side s else .err Err.invalidAccountData s := by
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
  <;> rw [inspectStep h.source h.eventSize]
  <;> cases Model.accepted (rows s event) <;> rfl

theorem finalizeEq (wire : Finalize s) (h : Model.accepted (rows s wallet) = true) :
    entrypoint input s = AuraObserveMarket.entrypoint input s := by
  rw [finalizeEntry wire,ite_eq_left h,wire.entry]

theorem releaseEq (wire : Release s side) (h : Model.accepted (rows s event) = true) :
    entrypoint input s = AuraObserveMarket.entrypoint input s := by
  rw [releaseEntry wire,ite_eq_left h,wire.entry]

theorem finalizeIff (wire : Finalize s) :
    entrypoint input s = .ok () t ↔ Model.accepted (rows s wallet) = true ∧
      AuraObserveMarket.entrypoint input s = .ok () t := by
  rw [finalizeEntry wire,wire.entry]
  cases Model.accepted (rows s wallet) <;> simp

theorem releaseIff (wire : Release s side) :
    entrypoint input s = .ok () t ↔ Model.accepted (rows s event) = true ∧
      AuraObserveMarket.entrypoint input s = .ok () t := by
  rw [releaseEntry wire,wire.entry]
  cases Model.accepted (rows s event) <;> simp

theorem submitEntry {a b c d ptr prog : Ptr}
    (count : s.readU64 input = 4)
    (parse : Input.parse4 input s = .ok (a,b,c,d,⟨ptr,160⟩,prog) s) :
    entrypoint input s = AuraProvenance.submit a b c d ptr prog s := by
  have n : Input.numAccounts input s = .ok 4 s := by
    simp only [Input.numAccounts,rawLoadU64,count]
  simp only [entrypoint,bind,SolanaM.bind,n,parse,SolanaM.require,
    show ((4:UInt64) == 6) = false by decide, show ((160:UInt64) == 128) = false by decide,
    Bool.false_eq_true,beq_self_eq_true,↓reduceIte,SolanaM.pure]

theorem admitEntry {a b c d ptr prog : Ptr}
    (count : s.readU64 input = 4)
    (parse : Input.parse4 input s = .ok (a,b,c,d,⟨ptr,128⟩,prog) s) :
    entrypoint input s = AuraProvenance.admit a b c d ptr prog s := by
  have n : Input.numAccounts input s = .ok 4 s := by
    simp only [Input.numAccounts,rawLoadU64,count]
  simp only [entrypoint,bind,SolanaM.bind,n,parse,
    show ((4:UInt64) == 6) = false by decide,Bool.false_eq_true,beq_self_eq_true,↓reduceIte]


section Lock
open AuraObserveMarket.Freeze (lengthPtr command programPtr Valid)
local notation "ev" => AuraObserveMarket.Freeze.event
theorem freezeEntry (count : s.readU64 input = 1) (len : s.readU64 lengthPtr = 40)
    (valid : Valid s ev command programPtr) :
    entrypoint input s =
      if Model.accepted (rows s ev) then AuraObserveEvent.freeze ev command programPtr s
      else .err Err.invalidAccountData s := by
  have accounts : Input.numAccounts input s = .ok 1 s := by
    simp only [Input.numAccounts,rawLoadU64,count]
  have cursor : AccountView.nextCursor (Input.firstAccount input) s = .ok lengthPtr s := by
    apply (nextCursor_ok_iff ..).mpr
    refine ⟨rfl,?_⟩
    have first : s.readU8 (Input.firstAccount input) = ABI.nonDupMarker := valid.distinct
    have size : s.readU64 (Input.firstAccount input + ABI.accDataLenOffset) = 672 := valid.size
    rw [first,size,ite_eq_left (by simp)]
    rfl
  have skip : Input.skipAccounts lengthPtr (1-1) s = .ok lengthPtr s := by
    rw [Input.skipAccounts,dite_eq_left (by decide)]
    rfl
  have enough : SolanaM.require (decide ((1 : UInt64) >= 1)) Err.notEnoughAccountKeys s =
      .ok () s := by rfl
  have parse : Input.parse1 input s = .ok (ev,⟨command,40⟩,programPtr) s := by
    simp only [Input.parse1,bind,SolanaM.bind,accounts,enough,cursor,skip,rawLoadU64,len]
    <;> rfl
  simp only [entrypoint,bind,SolanaM.bind,accounts,parse,SolanaM.require,
    show ((1 : UInt64) == 6) = false by decide, show ((1 : UInt64) == 4) = false by decide, show ((1 : UInt64) == 3) = false by decide,
    Bool.false_eq_true,
    beq_self_eq_true,↓reduceIte,SolanaM.pure]
  <;> rw [inspectStep valid.distinct valid.size]
  <;> cases Model.accepted (rows s ev) <;> rfl

end Lock
end Foundra.AuraFive.Wire
