import Foundra.AuraObserveMarket

/-! The V8 event account is mandatory for both settlement instructions.
    Finalization places it immediately after the wager. Payment puts a
    zero-data recipient between the wager and the same event. -/
set_option warningAsError true
open LeanSVM LeanSVM.Verify
namespace Foundra.AuraObserveMarket.Wire

abbrev input : Ptr := 0x400000000
abbrev record : AccountView := input + 8
abbrev stride (size : UInt64) := (size + ABI.accStrideRoundAdd) &&& ABI.align8Mask
abbrev wallet : AccountView := record + stride recordSize
abbrev event : AccountView := wallet + stride 0
abbrev finalLength := wallet + stride 672
abbrev finalCommand := finalLength + 8
abbrev finalProgram := finalCommand + 8
abbrev releaseLength := event + stride 672
abbrev releaseCommand := releaseLength + 8
abbrev releaseProgram := releaseCommand + 16

variable {s : SvmState} {side : UInt64}

structure Finalize (s : SvmState) : Prop where
  count : s.readU64 input = 2
  first : s.readU8 record = ABI.nonDupMarker
  size : s.readU64 (record + ABI.accDataLenOffset) = recordSize
  source : s.readU8 wallet = ABI.nonDupMarker
  eventSize : s.readU64 (wallet + ABI.accDataLenOffset) = 672
  len : s.readU64 finalLength = 8
  op : s.readU64 finalCommand = 3

structure Release (s : SvmState) (side : UInt64) : Prop where
  count : s.readU64 input = 3
  first : s.readU8 record = ABI.nonDupMarker
  size : s.readU64 (record + ABI.accDataLenOffset) = recordSize
  recipient : s.readU8 wallet = ABI.nonDupMarker
  zero : s.readU64 (wallet + ABI.accDataLenOffset) = 0
  source : s.readU8 event = ABI.nonDupMarker
  eventSize : s.readU64 (event + ABI.accDataLenOffset) = 672
  len : s.readU64 releaseLength = 16
  op : s.readU64 releaseCommand = 6
  selection : s.readU64 (releaseCommand + 8) = side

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

theorem Finalize.entry (h : Finalize s) :
    entrypoint input s = finalize record wallet finalProgram s := by
  have accounts : Input.numAccounts input s = .ok 2 s := by
    simp only [Input.numAccounts,rawLoadU64,h.count]
  have parse : Input.parse2 input s = .ok (record,wallet,⟨finalCommand,8⟩,finalProgram) s :=
    parseTwo h.count (cursor h.first h.size) (cursor h.source h.eventSize) h.len
  have op : loadU64 finalCommand 0 s = .ok 3 s := by
    simp only [loadU64,rawLoadU64,UInt64.add_zero,h.op]
  simp only [entrypoint,bind,SolanaM.bind,accounts,parse,SolanaM.require,
    show ((2 : UInt64) == 1) = false by decide,
    show ((2 : UInt64) == 5) = false by decide, show ((2 : UInt64) == 3) = false by decide,
    show ((8 : UInt64) == 88) = false by decide,
    show ((8 : UInt64) == 64) = false by decide, Bool.false_eq_true,
    beq_self_eq_true,↓reduceIte,SolanaM.pure,op]
  <;> rfl

theorem Release.entry (h : Release s side) :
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
    show ((3 : UInt64) == 5) = false by decide, Bool.false_eq_true,
    beq_self_eq_true,↓reduceIte,SolanaM.pure,op,select]
  <;> rfl

/-- The only one-account operations are initialization and locking.
    Neither accepts a legacy eight-byte finalization instruction. -/
theorem missingFinalizeEvent {p : AccountView} {ptr program : Ptr}
    (count : s.readU64 input = 1)
    (parsed : Input.parse1 input s = .ok (p,⟨ptr,8⟩,program) s) :
    entrypoint input s = .err Err.invalidInstructionData s := by
  have accounts : Input.numAccounts input s = .ok 1 s := by
    simp only [Input.numAccounts,rawLoadU64,count]
  simp only [entrypoint,bind,SolanaM.bind,accounts,parsed,SolanaM.require,
    show ((1 : UInt64) == 5) = false by decide, show ((1 : UInt64) == 3) = false by decide,
    show ((8 : UInt64) == 344) = false by decide, show ((8 : UInt64) == 40) = false by decide,
    Bool.false_eq_true,beq_self_eq_true,↓reduceIte,SolanaM.fail]
  <;> rfl

/-- No two-account instruction of length 16 can reach payment. Neither
    the side nor the opcode may bypass the missing event check. -/
theorem twoAccountPaymentRejected {p q : AccountView} {ix program : Ptr}
    (count : s.readU64 input = 2)
    (parsed : Input.parse2 input s = .ok (p,q,⟨ix,16⟩,program) s) :
    entrypoint input s = .err Err.invalidInstructionData s := by
  have accounts : Input.numAccounts input s = .ok 2 s := by
    simp only [Input.numAccounts,rawLoadU64,count]
  simp only [entrypoint,bind,SolanaM.bind,accounts,parsed,SolanaM.require,
    show ((2 : UInt64) == 1) = false by decide,
    show ((2 : UInt64) == 5) = false by decide, show ((2 : UInt64) == 3) = false by decide,
    show ((16 : UInt64) == 88) = false by decide,
    show ((16 : UInt64) == 64) = false by decide, show ((16 : UInt64) == 8) = false by decide,
    Bool.false_eq_true,beq_self_eq_true,↓reduceIte,SolanaM.pure,SolanaM.fail]
  <;> rfl

/-- Explicit legacy serialization, permitting arbitrary market and
    recipient data lengths, including the historical record sizes. -/
theorem missingReleaseEvent {marketSize recipientSize : UInt64}
    (count : s.readU64 input = 2)
    (first : s.readU8 record = ABI.nonDupMarker)
    (size : s.readU64 (record + ABI.accDataLenOffset) = marketSize)
    (recipient : s.readU8 (record + stride marketSize) = ABI.nonDupMarker)
    (amount : s.readU64 (record + stride marketSize + ABI.accDataLenOffset) = recipientSize)
    (len : s.readU64 (record + stride marketSize + stride recipientSize) = 16) :
    entrypoint input s = .err Err.invalidInstructionData s :=
  twoAccountPaymentRejected count (parseTwo count (cursor first size) (cursor recipient amount) len)

end Foundra.AuraObserveMarket.Wire
