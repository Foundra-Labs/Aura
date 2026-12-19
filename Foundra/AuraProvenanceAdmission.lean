import Foundra.AuraProvenance
import Foundra.AuraProvenanceEarnedProof
import Foundra.AuraProvenanceJournalProof

/-! Exact admission guard. The guard is independent of downstream writes.
    Each group leader must differ in both Earned record and source board
    from earlier leaders. Followers must use their own leader's pair. -/
set_option warningAsError true
open LeanSVM LeanSVM.Verify
namespace Foundra.AuraProvenance.Admission
open AuraProvenanceJournal (row)
open AuraProvenanceJournal.Proof (Linked Credentials linkedIff credentialsIff)

variable {s t : SvmState} {p data record board i : Ptr}
  {event journal actor earned ptr program : Ptr}

private theorem keyEq (a b : Ptr) (err : UInt64) (u : Unit) (x y : SvmState) :
    requireKeyEq a b err x = .ok u y ↔ readPubkey x a = readPubkey x b ∧ y = x :=
  requireKeyEq_ok_iff ..

private theorem keyNe (a b : Ptr) (err : UInt64) (u : Unit) (x y : SvmState) :
    requireKeyNe a b err x = .ok u y ↔ readPubkey x a ≠ readPubkey x b ∧ y = x :=
  requireKeyNe_ok_iff ..

private theorem nd (a : Ptr) (err : UInt64) (u : Unit) (x y : SvmState) :
    AccountView.requireNonDup a err x = .ok u y ↔ x.mem a = ABI.nonDupMarker ∧ y = x :=
  requireNonDup_ok_iff ..

private theorem wr (a : Ptr) (err : UInt64) (u : Unit) (x y : SvmState) :
    AccountView.requireWritable a err x = .ok u y ↔
      x.readU8 (a + ABI.accIsWritableOffset) ≠ 0 ∧ y = x :=
  requireWritable_ok_iff ..

private theorem sig (a : Ptr) (err : UInt64) (u : Unit) (x y : SvmState) :
    AccountView.requireSigner a err x = .ok u y ↔
      x.readU8 (a + ABI.accIsSignerOffset) ≠ 0 ∧ y = x :=
  requireSigner_ok_iff ..

private theorem existsUnit (q : Prop) : (∃ _ : Unit, q) ↔ q :=
  ⟨fun ⟨_,h⟩ => h,fun h => ⟨(),h⟩⟩

def NewPair (s : SvmState) (p record board : Ptr) : Prop :=
  readPubkey s (p + 112) ≠ readPubkey s record ∧
  readPubkey s (p + 144) ≠ readPubkey s board

def GroupRule (s : SvmState) (data i record board : Ptr) : Prop :=
  if i % 3 = 0 then
    (3 ≤ i → NewPair s (row data 0) record board) ∧
    (6 ≤ i → NewPair s (row data 3) record board)
  else
    let leader := row data (i - i % 3)
    readPubkey s (leader + 112) = readPubkey s record ∧
    readPubkey s (leader + 144) = readPubkey s board

theorem separateIff (u : Unit) :
    separate p record board s = .ok u t ↔ NewPair s p record board ∧ t = s := by
  simp only [separate,NewPair,bind_ok_iff,keyNe,and_assoc,exists_and_left,exists_eq_left,existsUnit]

theorem groupsIff (u : Unit) :
    groups data i record board s = .ok u t ↔ GroupRule s data i record board ∧ t = s := by
  cases u
  by_cases lead : i % 3 = 0
  · by_cases first : 3 ≤ i <;> by_cases second : 6 ≤ i <;>
      simp [groups,GroupRule,lead,first,second,bind_ok_iff,separateIff,pure_ok_iff,and_assoc]
  · simp [groups,GroupRule,lead,bind_ok_iff,keyEq,and_assoc]

def EventAccount (s : SvmState) (event program : Ptr) : Prop :=
  s.mem event = ABI.nonDupMarker ∧
  readPubkey s (AccountView.ownerPtr event) = readPubkey s program ∧
  s.readU64 (event + ABI.accDataLenOffset) = 672 ∧
  s.readU8 (event + ABI.accIsWritableOffset) ≠ 0

private theorem eventIff (u : Unit) :
    PublicMarket.writableOwned event program 672 s = .ok u t ↔
      EventAccount s event program ∧ t = s := by
  simp only [PublicMarket.writableOwned,ForecastMarket.requireOwnedAccount,
    AccountView.dataLen,EventAccount,bind_ok_iff,nd,wr,keyEq,rawLoadU64_ok_iff,
    require_ok_iff,beq_iff_eq,and_assoc,exists_and_left,exists_eq_left,existsUnit]

abbrev seat (s : SvmState) (ptr : Ptr) : UInt64 := s.readU64 (ptr + 8)

structure Eligible (s : SvmState) (event journal actor earned ptr program : Ptr) : Prop where
  target : EventAccount s event program
  linked : Linked s event journal program
  writable : s.readU8 (journal + ABI.accIsWritableOffset) ≠ 0
  distinct : s.mem actor = ABI.nonDupMarker
  signed : s.readU8 (actor + ABI.accIsSignerOffset) ≠ 0
  opcode : s.readU64 ptr = 11
  next : seat s ptr = s.readU64 (AccountView.dataPtr journal + 40)
  range : seat s ptr < 9
  pinned : readPubkey s (AccountView.keyPtr actor) =
    readPubkey s (AuraObservePost.keyAt (AccountView.dataPtr event) (seat s ptr))
  reputation : AuraProvenanceEarned.Eligible s earned (AccountView.keyPtr actor) (seat s ptr)
  sources : GroupRule s (AccountView.dataPtr journal) (seat s ptr)
    (AccountView.keyPtr earned) (AccountView.dataPtr earned + AuraEarned.boardOffset)
  fresh : Credentials s (AccountView.dataPtr journal) (ptr + 16)
  early : s.slot < s.readU64 (AccountView.dataPtr event + 80)

private def before (event journal actor program : Ptr) (k : SolanaM Unit) : SolanaM Unit := do
  PublicMarket.writableOwned event program 672
  AuraProvenanceJournal.linked event journal program
  AccountView.requireWritable journal
  AccountView.requireNonDup actor
  AccountView.requireSigner actor
  k

private def readSeat (ptr data : Ptr) (k : UInt64 → SolanaM Unit) : SolanaM Unit := do
  let op ← loadU64 ptr 0
  let i ← loadU64 ptr 8
  let next ← loadU64 data 40
  SolanaM.require (op == 11 && i == next && i < 9) Err.invalidInstructionData
  k i

private def sources (data e actor earned ptr i : Ptr) (k : SolanaM Unit) : SolanaM Unit := do
  let key := AccountView.keyPtr actor
  requireKeyEq key (AuraObservePost.keyAt e i) Err.invalidArgument
  AuraProvenanceEarned.check earned key i
  groups data i (AccountView.keyPtr earned) (AccountView.dataPtr earned + AuraEarned.boardOffset)
  AuraProvenanceJournal.credentials data (ptr + 16)
  k

private def timed (e : Ptr) (k : SolanaM Unit) : SolanaM Unit := do
  let cutoff ← loadU64 e 80
  let now ← getClockSlot
  SolanaM.require (now < cutoff) PositionTrading.outsideTradingWindow
  k

private theorem pieces :
    admit event journal actor earned ptr program =
      before event journal actor program
        (readSeat ptr (AccountView.dataPtr journal) fun j =>
          sources (AccountView.dataPtr journal) (AccountView.dataPtr event) actor earned ptr j
            (timed (AccountView.dataPtr event)
              (registerKeys (AccountView.dataPtr journal) (AccountView.dataPtr event) ptr j
                (AccountView.keyPtr earned) (AccountView.dataPtr earned + AuraEarned.boardOffset)))) :=
  rfl

private theorem beforeIff (k : SolanaM Unit) :
    before event journal actor program k s = .ok () t ↔
      EventAccount s event program ∧ Linked s event journal program ∧
      s.readU8 (journal + ABI.accIsWritableOffset) ≠ 0 ∧
      s.mem actor = ABI.nonDupMarker ∧ s.readU8 (actor + ABI.accIsSignerOffset) ≠ 0 ∧
      k s = .ok () t := by
  simp only [before,bind_ok_iff,eventIff,linkedIff,wr,nd,sig,and_assoc,
    exists_and_left,exists_eq_left,existsUnit]

private theorem readSeatIff (k : UInt64 → SolanaM Unit) :
    readSeat ptr data k s = .ok () t ↔
      s.readU64 ptr = 11 ∧ seat s ptr = s.readU64 (data + 40) ∧ seat s ptr < 9 ∧
      k (seat s ptr) s = .ok () t := by
  simp only [readSeat,bind_ok_iff,loadU64_ok_iff,UInt64.add_zero,require_ok_iff,
    Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,and_assoc,exists_and_left,exists_eq_left,
    existsUnit,seat]

private theorem sourcesIff (e : Ptr) (k : SolanaM Unit) :
    sources data e actor earned ptr i k s = .ok () t ↔
      readPubkey s (AccountView.keyPtr actor) = readPubkey s (AuraObservePost.keyAt e i) ∧
      AuraProvenanceEarned.Eligible s earned (AccountView.keyPtr actor) i ∧
      GroupRule s data i (AccountView.keyPtr earned) (AccountView.dataPtr earned + AuraEarned.boardOffset) ∧
      Credentials s data (ptr + 16) ∧ k s = .ok () t := by
  simp only [sources,bind_ok_iff,keyEq,AuraProvenanceEarned.checkIff,groupsIff,credentialsIff,
    and_assoc,exists_and_left,exists_eq_left,existsUnit]

private theorem timedIff (e : Ptr) (k : SolanaM Unit) (sp : s.stackSp = 0x200001000) :
    timed e k s = .ok () t ↔ s.slot < s.readU64 (e + 80) ∧
      ∃ u, getClockSlot s = .ok s.slot u ∧ k u = .ok () t := by
  simp only [timed,bind_ok_iff,loadU64_ok_iff,require_ok_iff,decide_eq_true_eq]
  constructor
  · rintro ⟨_,_,⟨rfl,rfl⟩,now,u,clock,_,_,⟨early,rfl⟩,effect⟩
    have actual := (getClockSlot_ok_spec now _ _ (by rw [sp]; decide) (by rw [sp]; decide) clock).1
    subst now
    exact ⟨early,_,clock,effect⟩
  · rintro ⟨early,u,clock,effect⟩
    exact ⟨_,_,⟨rfl,rfl⟩,_,_,clock,(),_,⟨early,rfl⟩,effect⟩

/-- The source admission opcode reaches registerKeys only after checking
    every eligibility condition on the initial account bytes. The clock
    syscall may use stack scratch space before the write. -/
theorem admitIff (sp : s.stackSp = 0x200001000) :
    admit event journal actor earned ptr program s = .ok () t ↔
      Eligible s event journal actor earned ptr program ∧
      ∃ u, getClockSlot s = .ok s.slot u ∧
        registerKeys (AccountView.dataPtr journal) (AccountView.dataPtr event) ptr (seat s ptr)
          (AccountView.keyPtr earned) (AccountView.dataPtr earned + AuraEarned.boardOffset)
          u = .ok () t := by
  rw [pieces,beforeIff,readSeatIff,sourcesIff,timedIff _ _ sp]
  constructor
  · rintro ⟨target,link,write,free,signed,op,next,range,key,rep,source,fresh,early,effect⟩
    exact ⟨⟨target,link,write,free,signed,op,next,range,key,rep,source,fresh,early⟩,effect⟩
  · rintro ⟨h,effect⟩
    exact ⟨h.target,h.linked,h.writable,h.distinct,h.signed,h.opcode,h.next,h.range,
      h.pinned,h.reputation,h.sources,h.fresh,h.early,effect⟩

/-- Even if either advisory ballot has already been cast, the market
    admission implies the two original jobs were won by these wallets. -/
theorem priorClaims (sp : s.stackSp = 0x200001000)
    (ok : admit event journal actor earned ptr program s = .ok () t)
    {initial : AuraEarned.Ledger} {calls : List AuraEarned.Call} {owns : Pubkey → Bool}
    (h : AuraEarned.History initial calls (AuraEarned.ledger (AccountView.dataPtr earned) s))
    (vacant : ∀ j, initial.phase j = 0)
    (member : owns (readPubkey s (AccountView.keyPtr actor)) = true) :
    seat s ptr % 3 ∈ AuraEarned.ownedJobs owns calls ∧
    seat s ptr % 3 + 4 ∈ AuraEarned.ownedJobs owns calls :=
  AuraProvenanceEarned.twoClaims h vacant member
    ((AuraProvenanceEarned.checkIff ()).mpr ⟨((admitIff sp).mp ok).1.reputation,rfl⟩)

theorem entry {input : Ptr} (count : s.readU64 input = 4)
    (parse : Input.parse4 input s = .ok (event,journal,actor,earned,⟨ptr,128⟩,program) s) :
    entrypoint input s = admit event journal actor earned ptr program s := by
  have accounts : Input.numAccounts input s = .ok 4 s := by
    simp only [Input.numAccounts,rawLoadU64,count]
  simp only [entrypoint,bind,SolanaM.bind,accounts,parse,
    show ((4 : UInt64) == 6) = false by decide, Bool.false_eq_true,beq_self_eq_true,↓reduceIte]

end Foundra.AuraProvenance.Admission
