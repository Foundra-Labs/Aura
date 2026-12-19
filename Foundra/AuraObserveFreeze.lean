import Foundra.AuraObserveDecision

/-! A permissionless caller may lock the evidence as soon as a unique
    certificate exists and the review deadline has passed. Missing
    evidence neither creates a lock nor spends any of the evidence window. -/
set_option warningAsError true
open LeanSVM LeanSVM.Verify
namespace Foundra.AuraObserveMarket.Freeze
open AuraObserveEvent (freeze tally)

variable {s t : SvmState} {e : AccountView} {ptr program : Ptr} {w : UInt64}

/-- No signature or observer participation is required at the time of locking. -/
structure Valid (s : SvmState) (e : AccountView) (ptr program : Ptr) : Prop where
  distinct : s.mem e = ABI.nonDupMarker
  owner : readPubkey s (AccountView.ownerPtr e) = readPubkey s program
  size : s.readU64 (e + ABI.accDataLenOffset) = 672
  writable : s.readU8 (e + ABI.accIsWritableOffset) ≠ 0
  opcode : s.readU64 ptr = 10
  terms : readPubkey s (ptr + 8) = readPubkey s (AccountView.dataPtr e + 16)
  version : word s e 0 = 8
  openRow : word s e 8 = 0

private theorem keyOK (a b : Ptr) (err : UInt64) (u : Unit) (x y : SvmState) :
    requireKeyEq a b err x = .ok u y ↔ readPubkey x a = readPubkey x b ∧ y = x :=
  requireKeyEq_ok_iff ..

private theorem ndOK (a : Ptr) (err : UInt64) (u : Unit) (x y : SvmState) :
    AccountView.requireNonDup a err x = .ok u y ↔ x.mem a = ABI.nonDupMarker ∧ y = x :=
  requireNonDup_ok_iff ..

private def enter (e ptr program : Ptr) (k : SolanaM Unit) : SolanaM Unit := do
  PublicMarket.writableOwned e program 672
  let op ← loadU64 ptr 0
  SolanaM.require (op == 10) Err.invalidInstructionData
  requireKeyEq (ptr + 8) (AccountView.dataPtr e + 16) Err.invalidInstructionData
  let version ← AccountView.readDataU64 e 0
  let locked ← AccountView.readDataU64 e 8
  SolanaM.require (version == 8 && locked == 0) Err.invalidAccountData
  k

private def lock (e : Ptr) : SolanaM Unit := do
  let result ← tally e
  SolanaM.require (result != 0) Err.invalidAccountData
  let earliest ← AccountView.readDataU64 e 88
  let now ← getClockSlot
  SolanaM.require (earliest <= now) PositionTrading.outsideTradingWindow
  AccountView.writeDataU64 e 8 1

private theorem splitFreeze : freeze e ptr program = enter e ptr program (lock e) := rfl

private theorem enterIff (k : SolanaM Unit) :
    enter e ptr program k s = .ok () t ↔ Valid s e ptr program ∧ k s = .ok () t := by
  have wr (a : Ptr) (err : UInt64) (u : Unit) (x y : SvmState) :
      AccountView.requireWritable a err x = .ok u y ↔
        x.readU8 (a + ABI.accIsWritableOffset) ≠ 0 ∧ y = x :=
    requireWritable_ok_iff ..
  simp only [enter,PublicMarket.writableOwned,ForecastMarket.requireOwnedAccount,
    AccountView.dataLen,AccountView.readDataU64,bind_ok_iff,ndOK,keyOK,wr,rawLoadU64_ok_iff,
    loadU64_ok_iff,require_ok_iff,UInt64.add_zero,beq_iff_eq,Bool.and_eq_true]
  constructor
  · rintro ⟨_,_,⟨_,_,⟨_,_,⟨nd,rfl⟩,_,_,⟨own,rfl⟩,_,_,⟨rfl,rfl⟩,len,rfl⟩,write,rfl⟩,
      _,_,⟨rfl,rfl⟩,_,_,⟨op,rfl⟩,_,_,⟨terms,rfl⟩,_,_,⟨rfl,rfl⟩,_,_,⟨rfl,rfl⟩,
      _,_,⟨⟨version,fresh⟩,rfl⟩,last⟩
    exact ⟨⟨nd,own,len,write,op,terms,version,fresh⟩,last⟩
  · rintro ⟨⟨nd,own,len,write,op,terms,version,fresh⟩,last⟩
    exact ⟨(),_,⟨(),_,⟨(),_,⟨nd,rfl⟩,(),_,⟨own,rfl⟩,_,_,⟨rfl,rfl⟩,len,rfl⟩,write,rfl⟩,
      _,_,⟨rfl,rfl⟩,(),_,⟨op,rfl⟩,(),_,⟨terms,rfl⟩,_,_,⟨rfl,rfl⟩,_,_,⟨rfl,rfl⟩,
      (),_,⟨⟨version,fresh⟩,rfl⟩,last⟩

theorem freezeIff (sp : s.stackSp = 0x200001000) :
    freeze e ptr program s = .ok () t ↔
    Valid s e ptr program ∧ ruling s e ≠ 0 ∧ word s e 88 ≤ s.slot ∧
      ∃ u, getClockSlot s = .ok s.slot u ∧ t = u.writeU64 (e + (ABI.accDataOffset + 8)) 1 := by
  have counts (k : UInt64) (u z : SvmState) :
      tally e u = .ok k z ↔ k = ruling u e ∧ z = u := by
    rw [tallyExact,SvmStep.ok.injEq]
    exact and_congr eq_comm eq_comm
  rw [splitFreeze,enterIff]
  refine and_congr_right fun _ => ?_
  simp only [lock,bind_ok_iff,counts,require_ok_iff,bne_iff_ne,AccountView.readDataU64,
    AccountView.writeDataU64,rawLoadU64_ok_iff,decide_eq_true_eq,rawStoreU64_ok_iff]
  constructor
  · rintro ⟨_,_,⟨rfl,rfl⟩,_,_,⟨done,rfl⟩,_,_,⟨rfl,rfl⟩,now,u,clock,_,_,⟨late,rfl⟩,effect⟩
    have actual := (getClockSlot_ok_spec now _ _ (by rw [sp]; decide) (by rw [sp]; decide) clock).1
    subst now
    exact ⟨done,late,_,clock,effect⟩
  · rintro ⟨done,late,u,clock,effect⟩
    exact ⟨_,_,⟨rfl,rfl⟩,(),_,⟨done,rfl⟩,_,_,⟨rfl,rfl⟩,_,_,clock,(),_,⟨late,rfl⟩,effect⟩

theorem canFreeze (sp : s.stackSp = 0x200001000) (valid : Valid s e ptr program)
    (done : ruling s e ≠ 0) (late : word s e 88 ≤ s.slot) :
    ∃ t, freeze e ptr program s = .ok () t := by
  obtain ⟨u,clock,_,_⟩ := getClockSlot_succeeds s (by rw [sp]; decide) (by rw [sp]; decide)
  exact ⟨_,(freezeIff sp).mpr ⟨valid,done,late,u,clock,rfl⟩⟩

/-- An absent or conflicting certificate rejects with literally the
    original state, even when all other account checks succeed. -/
theorem retryable (valid : Valid s e ptr program) (waiting : ruling s e = 0) :
    freeze e ptr program s = .err Err.invalidAccountData s := by
  have started := (enterIff (t := s) (pure ())).mpr ⟨valid,rfl⟩
  simp only [enter,bind_ok_iff,pure_ok_iff] at started
  obtain ⟨_,_,own,_,_,op,_,_,check,_,_,terms,_,_,ver,_,_,flag,_,_,fresh,_,rfl⟩ := started
  rw [splitFreeze]
  simp only [enter,bind,SolanaM.bind,own,op,check,terms,ver,flag,fresh]
  simp only [lock,bind,SolanaM.bind,tallyExact,waiting]
  rfl

abbrev input : Ptr := 0x400000000
abbrev event : AccountView := input + 8
abbrev lengthPtr := event + ((672 + ABI.accStrideRoundAdd) &&& ABI.align8Mask)
abbrev command := lengthPtr + 8
abbrev programPtr := command + 40

/-- Only the lock field changes in the account. In particular this
    protects the raw scores, posting slots, observer keys and terms. -/
theorem frame (sp : s.stackSp = 0x200001000) (ok : freeze event ptr program s = .ok () t) :
    word t event 8 = 1 ∧
    memEqRange t.mem s.mem event (ABI.accDataOffset + 8) ∧
    memEqRange t.mem s.mem (event + (ABI.accDataOffset + 16)) 656 := by
  obtain ⟨_,_,_,u,clock,rfl⟩ := (freezeIff sp).mp ok
  have kept := (getClockSlot_ok_spec s.slot s u (by rw [sp]; decide) (by rw [sp]; decide) clock).2.2
  rw [sp] at kept
  refine ⟨readU64_writeU64_same' ..,?_,?_⟩
  all_goals
    intro x hx
    simp only [inSpan,event,input,ABI.accDataOffset,UInt64.reduceAdd,UInt64.reduceToNat] at hx
    rw [mem_writeU64_outside_span _ _ _ _ (by decide) (by
      simp only [inSpan,event,input,ABI.accDataOffset,UInt64.reduceAdd,UInt64.reduceToNat]
      omega)]
    apply kept
    simp only [inSpan,UInt64.reduceSub,UInt64.reduceToNat]
    omega

theorem locked (sp : s.stackSp = 0x200001000) (ok : freeze event ptr program s = .ok () t) :
    Certified t event ∧ rows t event = rows s event ∧ ruling t event = ruling s event := by
  obtain ⟨bit,_,same⟩ := frame sp ok
  have kept : rows t event = rows s event := by
    simp only [rows,List.cons.injEq,and_true]
    repeat' apply And.intro
    all_goals
      exact readU64_eq_of_memEqRange (by decide) (memEqRange_sub same (by decide) (by decide))
  have eq : ruling t event = ruling s event := congrArg resolve kept
  refine ⟨⟨bit,?_⟩,kept,eq⟩
  rw [eq]
  exact ((freezeIff sp).mp ok).2.1

theorem safe (sp : s.stackSp = 0x200001000) (ok : freeze event ptr program s = .ok () t)
    (real : outcome w) (bounded : errors (rows s event) w ≤ 3) :
    Certified t event ∧ ruling t event = w := by
  obtain ⟨cert,_,eq⟩ := locked sp ok
  exact ⟨cert,eq.trans (correct rfl real bounded (((freezeIff sp).mp ok).2.1))⟩

/-- The raw one-account instruction dispatches to this handler. -/
theorem entry (count : s.readU64 input = 1) (len : s.readU64 lengthPtr = 40)
    (valid : Valid s event command programPtr) :
    entrypoint input s = freeze event command programPtr s := by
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
  have parse : Input.parse1 input s = .ok (event,⟨command,40⟩,programPtr) s := by
    simp only [Input.parse1,bind,SolanaM.bind,accounts,enough,cursor,skip,rawLoadU64,len]
    <;> rfl
  simp only [entrypoint,bind,SolanaM.bind,accounts,parse,SolanaM.require,
    show ((1 : UInt64) == 5) = false by decide, show ((1 : UInt64) == 3) = false by decide,
    show ((40 : UInt64) == 344) = false by decide, Bool.false_eq_true,
    beq_self_eq_true,↓reduceIte,SolanaM.pure]
  <;> rfl

/-- A valid one-account request with enough evidence locks the right result. -/
theorem sufficient (sp : s.stackSp = 0x200001000) (count : s.readU64 input = 1)
    (len : s.readU64 lengthPtr = 40) (valid : Valid s event command programPtr)
    (late : word s event 88 ≤ s.slot) (real : outcome w)
    (bounded : errors (rows s event) w ≤ 3) (missing : (rows s event).count 0 ≤ 2) :
    ∃ t, entrypoint input s = .ok () t ∧ Certified t event ∧ ruling t event = w ∧
      rows t event = rows s event := by
  have right : ruling s event = w := available rfl real bounded missing
  have done : ruling s event ≠ 0 := by
    rw [right]
    rcases real with rfl|rfl|rfl <;> decide
  obtain ⟨post,ok⟩ := canFreeze sp valid done late
  obtain ⟨cert,kept,eq⟩ := locked sp ok
  exact ⟨post,by rw [entry count len valid]; exact ok,cert,eq.trans right,kept⟩

end Foundra.AuraObserveMarket.Freeze
