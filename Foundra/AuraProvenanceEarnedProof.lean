import Foundra.AuraProvenanceEarned
import Foundra.AuraEarnedCoalition
import Foundra.AuraEarnedReport

/-! An observer qualifies by completing two distinct jobs in the same
    precommitted Earned record. Each of the three records covers one
    group of three seats. Jobs are scoped by record and may be credited
    only to the original claiming wallet. No vote choice grants weight. -/
set_option warningAsError true
open LeanSVM LeanSVM.Verify
namespace Foundra.AuraProvenanceEarned

def owner : Pubkey :=
  ⟨0x83d259a1bc1ec3da, 0xcda17f0dd91f34f8, 0x797f65abcc5ebf95, 0xe3fb6ae5672e6652⟩

def Record (s : SvmState) (earned : AccountView) : Prop :=
  s.mem earned = ABI.nonDupMarker ∧
  readPubkey s (AccountView.ownerPtr earned) = owner ∧
  s.readU64 (earned + ABI.accDataLenOffset) = AuraEarned.recordSize ∧
  s.readU64 (AccountView.dataPtr earned) = 1 ∧
  readPubkey s (AccountView.dataPtr earned + AuraEarned.boardOffset) ≠ Pubkey.zero ∧
  readPubkey s (AccountView.dataPtr earned + AuraEarned.proposalOffset) ≠ Pubkey.zero

def Credited (s : SvmState) (data wallet index : Ptr) : Prop :=
  let row := AuraEarned.jobPtr data index
  1 ≤ s.readU64 row ∧ s.readU64 row ≤ 3 ∧
  s.readU64 (row + 40) ≤ 0xffffffff ∧ s.readU64 (row + 48) ≤ 0xffffffff ∧
  (s.readU64 (row + 40) ||| s.readU64 (row + 48)) ≠ 0 ∧
  readPubkey s (row + 8) = readPubkey s wallet

def Eligible (s : SvmState) (earned wallet seat : Ptr) : Prop :=
  seat < 9 ∧ Record s earned ∧
  Credited s (AccountView.dataPtr earned) wallet (seat % 3) ∧
  Credited s (AccountView.dataPtr earned) wallet (seat % 3 + 4)

variable {s t : SvmState} {earned data wallet seat index : Ptr}

private theorem digestIff (p : Ptr) (u : Unit) (x y : SvmState) :
    ForecastMarket.requireDigest p x = .ok u y ↔
      readPubkey x p ≠ Pubkey.zero ∧ y = x := by
  simp only [ForecastMarket.requireDigest,bind_ok_iff,require_ok_iff,loadU64_ok_iff,
    UInt64.add_zero,bne_iff_ne,ne_eq,UInt64.or_eq_zero_iff,readPubkey,Pubkey.zero,Pubkey.mk.injEq]
  constructor
  · rintro ⟨_,_,⟨rfl,rfl⟩,_,_,⟨rfl,rfl⟩,_,_,⟨rfl,rfl⟩,_,_,⟨rfl,rfl⟩,done⟩
    simpa only [and_assoc] using done
  · intro done
    exact ⟨_,_,⟨rfl,rfl⟩,_,_,⟨rfl,rfl⟩,_,_,⟨rfl,rfl⟩,_,_,⟨rfl,rfl⟩,by simpa only [and_assoc] using done⟩

private theorem ndIff (p : Ptr) (err : UInt64) (u : Unit) (x y : SvmState) :
    AccountView.requireNonDup p err x = .ok u y ↔ x.mem p = ABI.nonDupMarker ∧ y = x :=
  requireNonDup_ok_iff ..

theorem headerIff (u : Unit) :
    header earned s = .ok u t ↔ Record s earned ∧ t = s := by
  simp only [header,AccountView.dataLen,bind_ok_iff,ndIff,loadU64_ok_iff,UInt64.add_zero,
    require_ok_iff,Bool.and_eq_true,beq_iff_eq,rawLoadU64_ok_iff,digestIff,
    Record,owner,readPubkey,Pubkey.mk.injEq]
  constructor
  · rintro ⟨_,_,⟨nd,rfl⟩,_,_,⟨rfl,rfl⟩,_,_,⟨rfl,rfl⟩,_,_,⟨rfl,rfl⟩,_,_,⟨rfl,rfl⟩,
      _,_,⟨⟨⟨⟨a,b⟩,c⟩,d⟩,rfl⟩,_,_,⟨rfl,rfl⟩,_,_,⟨rfl,rfl⟩,_,_,⟨⟨len,v⟩,rfl⟩,
      _,_,⟨board,rfl⟩,proposal,rfl⟩
    exact ⟨⟨nd,⟨a,b,c,d⟩,len,v,board,proposal⟩,rfl⟩
  · rintro ⟨⟨nd,⟨a,b,c,d⟩,len,v,board,proposal⟩,rfl⟩
    exact ⟨(),_,⟨nd,rfl⟩,_,_,⟨rfl,rfl⟩,_,_,⟨rfl,rfl⟩,_,_,⟨rfl,rfl⟩,_,_,⟨rfl,rfl⟩,
      (),_,⟨⟨⟨⟨a,b⟩,c⟩,d⟩,rfl⟩,_,_,⟨rfl,rfl⟩,_,_,⟨rfl,rfl⟩,(),_,⟨⟨len,v⟩,rfl⟩,
      (),_,⟨board,rfl⟩,proposal,rfl⟩

private theorem keyIff (p q : Ptr) (err : UInt64) (u : Unit) (x y : SvmState) :
    requireKeyEq p q err x = .ok u y ↔ readPubkey x p = readPubkey x q ∧ y = x :=
  requireKeyEq_ok_iff ..

theorem jobIff (u : Unit) :
    job data wallet index s = .ok u t ↔ Credited s data wallet index ∧ t = s := by
  simp only [job,bind_ok_iff,loadU64_ok_iff,UInt64.add_zero,require_ok_iff,keyIff,
    Bool.and_eq_true,decide_eq_true_eq,bne_iff_ne,Credited]
  constructor
  · rintro ⟨_,_,⟨rfl,rfl⟩,_,_,⟨rfl,rfl⟩,_,_,⟨rfl,rfl⟩,_,_,
      ⟨⟨⟨⟨⟨lo,hi⟩,x⟩,y⟩,nz⟩,rfl⟩,key,rfl⟩
    exact ⟨⟨lo,hi,x,y,nz,key⟩,rfl⟩
  · rintro ⟨⟨lo,hi,x,y,nz,key⟩,rfl⟩
    exact ⟨_,_,⟨rfl,rfl⟩,_,_,⟨rfl,rfl⟩,_,_,⟨rfl,rfl⟩,(),_,
      ⟨⟨⟨⟨⟨lo,hi⟩,x⟩,y⟩,nz⟩,rfl⟩,key,rfl⟩

theorem checkIff (u : Unit) :
    check earned wallet seat s = .ok u t ↔ Eligible s earned wallet seat ∧ t = s := by
  simp only [check,bind_ok_iff,require_ok_iff,decide_eq_true_eq,headerIff,jobIff,Eligible]
  constructor
  · rintro ⟨_,_,⟨bound,rfl⟩,_,_,⟨record,rfl⟩,_,_,⟨first,rfl⟩,second,rfl⟩
    exact ⟨⟨bound,record,first,second⟩,rfl⟩
  · rintro ⟨⟨bound,record,first,second⟩,rfl⟩
    exact ⟨(),_,⟨bound,rfl⟩,(),_,⟨record,rfl⟩,(),_,⟨first,rfl⟩,second,rfl⟩

open AuraEarned (Ledger Call History ledger ownedJobs)

/-- Trace an active OR spent job back to a claim in the signers'
    actual accepted-call history, not a self-reported credit. -/
theorem traceOwner {a z : Ledger} {calls : List Call} (h : History a calls z)
    (owns : Pubkey → Bool) (j : UInt64) (active : 0 < z.phase j)
    (coalition : owns (z.owner j) = true) :
    (0 < a.phase j ∧ owns (a.owner j) = true) ∨ j ∈ ownedJobs owns calls := by
  induction h with
  | nil => exact .inl ⟨active,coalition⟩
  | @step c rest last tail ih =>
    obtain ⟨frame,action⟩ := AuraEarned.ownerEffect c
    have move := AuraEarned.nativeChange c
    unfold ownedJobs AuraEarned.claims
    rw [AuraEarned.selectedCons]
    rcases ih active coalition with ⟨positive,selected⟩ | earnedEarlier
    · by_cases same : j = c.job
      · subst j
        rcases action with ⟨op,credit⟩|⟨vote,_,sameKey⟩
        · rw [credit] at selected
          rw [ite_eq_left ⟨selected,op⟩]
          exact .inr List.mem_cons_self
        · rw [sameKey] at selected
          rcases move.action with ⟨op,_⟩|⟨_,phase,_⟩
          · rw [op] at vote
            contradiction
          · exact .inl ⟨by rw [phase]; decide,selected⟩
      · rw [move.other j same] at positive
        rw [frame j same] at selected
        exact .inl ⟨positive,selected⟩
    · right
      split
      · exact List.mem_cons_of_mem _ earnedEarlier
      · exact earnedEarlier

/-- Every attributed claim was signed and checked against at least
    one historical ballot. The job is independent of the new outcome. -/
theorem signedRecount {owns : Pubkey → Bool} {calls : List Call} {j : UInt64}
    (owned : j ∈ ownedJobs owns calls) :
    ∃ c ∈ calls, c.op = 1 ∧ c.job = j ∧ owns c.signer = true ∧
      c.s.readU8 (c.actor + ABI.accIsSignerOffset) ≠ 0 ∧
      ∃ i, i < AuraCouncil.seatCount ∧
        (AuraEarned.snapshotVote c.s c.data j i 1 = true ∨
          AuraEarned.snapshotVote c.s c.data j i 2 = true) := by
  simp only [ownedJobs,AuraEarned.claims,AuraEarned.jobs,List.mem_map,List.mem_filter,
    beq_iff_eq] at owned
  obtain ⟨c,⟨⟨mem,selected⟩,op⟩,rfl⟩ := owned
  have auth := AuraEarned.authorizedUpdate c.parse c.layout c.init c.ok
  refine ⟨c,mem,op,rfl,selected,auth.2.1,?_⟩
  rcases (AuraEarned.entryEffect c.parse c.layout c.init c.ok).2 with ⟨_,claim⟩ | ⟨vote,_⟩
  · exact AuraEarned.claimWitness claim
  · rw [show c.s.readU64 c.ix = 1 from op] at vote
    contradiction

private theorem creditedClaim {a : Ledger} {calls : List Call} {owns : Pubkey → Bool}
    (h : History a calls (ledger data s)) (empty : ∀ j, a.phase j = 0)
    (valid : index < 8) (credit : Credited s data wallet index)
    (member : owns (readPubkey s wallet) = true) : index ∈ ownedJobs owns calls := by
  have pos : 0 < (ledger data s).phase index := by
    simp only [ledger,valid,↓reduceIte]
    exact UInt64.le_iff_toNat_le.mp credit.1
  have key : owns ((ledger data s).owner index) = true := by
    simp only [ledger,valid,↓reduceIte,credit.2.2.2.2.2,member]
  exact (traceOwner h owns index pos key).resolve_left (by simp [empty])

/-- The two jobs must have been earned by this coalition in the record's
    continuous history from a vacant ledger. -/
theorem twoClaims {a : Ledger} {calls : List Call} {owns : Pubkey → Bool}
    (h : History a calls (ledger (AccountView.dataPtr earned) s)) (empty : ∀ j, a.phase j = 0)
    (member : owns (readPubkey s wallet) = true)
    (admit : check earned wallet seat s = .ok () t) :
    seat % 3 ∈ ownedJobs owns calls ∧ seat % 3 + 4 ∈ ownedJobs owns calls := by
  obtain ⟨⟨_,_,first,second⟩,_⟩ := (checkIff _).mp admit
  have small : (seat % 3).toNat < 3 := by simp; omega
  refine ⟨creditedClaim h empty ?_ first member,creditedClaim h empty ?_ second member⟩
  all_goals
    simp only [UInt64.lt_iff_toNat_lt,UInt64.toNat_add,UInt64.toNat_ofNat]
    omega

abbrev Seat := Fin 9
abbrev Group := Fin 3
abbrev Work := Pubkey × UInt64

def group (i : Seat) : Group := ⟨i.val / 3,by omega⟩
def localIndex (i : Seat) : UInt64 := UInt64.ofNat i.val % 3

/-- Record address plus job, never merely the slot or the wallet. -/
def task (roster : Group → Pubkey) (second : Bool) (i : Seat) : Work :=
  (roster (group i), if second then localIndex i + 4 else localIndex i)

def work (roster : Group → Pubkey) (seats : List Seat) : List Work :=
  seats.map (task roster false) ++ seats.map (task roster true)

def Distinct (roster : Group → Pubkey) : Prop :=
  ∀ x y, roster x = roster y → x = y

/-- Each accepted seat must carry the corresponding record's job history.
    The binding to an actual finalized account history is a bank premise. -/
def Admitted (roster : Group → Pubkey) (owns : Pubkey → Bool)
    (logs : Pubkey → List Call) (i : Seat) : Prop :=
  ∃ (a : Ledger) (before after : SvmState) (account signer : Ptr),
    readPubkey before (AccountView.keyPtr account) = roster (group i) ∧
    History a (logs (roster (group i))) (ledger (AccountView.dataPtr account) before) ∧
    (∀ j, a.phase j = 0) ∧ owns (readPubkey before signer) = true ∧
    check account signer (UInt64.ofNat i.val) before = .ok () after

variable {roster : Group → Pubkey} {seats : List Seat}
  {logs : Pubkey → List Call} {owns : Pubkey → Bool}

private theorem slotUnique : ∀ i j : Seat, group i = group j →
    ∀ a b : Bool, (if a then localIndex i + 4 else localIndex i) =
      (if b then localIndex j + 4 else localIndex j) → i = j ∧ a = b := by decide

theorem taskUnique (distinct : Distinct roster) {i j : Seat} {a b : Bool}
    (same : task roster a i = task roster b j) : i = j ∧ a = b := by
  obtain ⟨key,index⟩ := Prod.mk.inj same
  exact slotUnique i j (distinct _ _ key) a b index

private theorem mapUnique {α β : Type} {f : α → β}
    (injective : ∀ x y, f x = f y → x = y) {l : List α} (nd : l.Nodup) :
    (l.map f).Nodup := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨absent,tail⟩ := List.nodup_cons.mp nd
    refine List.nodup_cons.mpr ⟨?_,ih tail⟩
    intro bad
    obtain ⟨y,mem,eq⟩ := List.mem_map.mp bad
    exact absent (injective _ _ eq ▸ mem)

theorem workDistinct (distinct : Distinct roster) (unique : seats.Nodup) :
    (work roster seats).Nodup := by
  apply List.nodup_append.mpr
  refine ⟨mapUnique (fun _ _ h => (taskUnique distinct h).1) unique,
    mapUnique (fun _ _ h => (taskUnique distinct h).1) unique,?_⟩
  rintro x first y second rfl
  obtain ⟨i,_,a⟩ := List.mem_map.mp first
  obtain ⟨j,_,b⟩ := List.mem_map.mp second
  have bad : false = true := (taskUnique distinct (a.trans b.symm)).2
  contradiction

theorem workOwned (admitted : ∀ i ∈ seats, Admitted roster owns logs i)
    (w : Work) (mem : w ∈ work roster seats) : w.2 ∈ ownedJobs owns (logs w.1) := by
  rcases List.mem_append.mp mem with first|second
  · obtain ⟨i,here,rfl⟩ := List.mem_map.mp first
    obtain ⟨_,_,_,_,_,_,history,zero,member,ok⟩ := admitted i here
    exact (twoClaims history zero member ok).1
  · obtain ⟨i,here,rfl⟩ := List.mem_map.mp second
    obtain ⟨_,_,_,_,_,_,history,zero,member,ok⟩ := admitted i here
    exact (twoClaims history zero member ok).2

/-- Changing wallets cannot get more seats from a fixed set of job wins.
    The job budget need not be deduplicated. -/
theorem coalitionCost (distinct : Distinct roster) (unique : seats.Nodup)
    (admitted : ∀ i ∈ seats, Admitted roster owns logs i) (budget : List Work)
    (only : ∀ g, ∀ j ∈ ownedJobs owns (logs (roster g)), (roster g,j) ∈ budget) :
    2 * seats.length ≤ budget.length := by
  have sub : work roster seats ⊆ budget := by
    intro w mem
    have earned := workOwned admitted w mem
    rcases List.mem_append.mp mem with first|second
    · obtain ⟨i,_,rfl⟩ := List.mem_map.mp first
      exact only (group i) _ earned
    · obtain ⟨i,_,rfl⟩ := List.mem_map.mp second
      exact only (group i) _ earned
  have len := (workDistinct distinct unique).length_le_of_subset sub
  simp only [work,List.length_append,List.length_map] at len
  omega

/-- Any four observers must span at least two different records and
    require eight distinct, prior job claims by their signing group. -/
theorem fourSeatCost (distinct : Distinct roster) (unique : seats.Nodup)
    (admitted : ∀ i ∈ seats, Admitted roster owns logs i) (four : 4 ≤ seats.length) :
    (work roster seats).Nodup ∧ 8 ≤ (work roster seats).length ∧
    (∀ w ∈ work roster seats, w.2 ∈ ownedJobs owns (logs w.1)) ∧
    ∃ i ∈ seats, ∃ j ∈ seats, roster (group i) ≠ roster (group j) := by
  refine ⟨workDistinct distinct unique,?_,workOwned admitted,?_⟩
  · simp only [work,List.length_append,List.length_map]
    omega
  · apply Classical.byContradiction
    intro single
    have same (i : Seat) (hi : i ∈ seats) (j : Seat) (hj : j ∈ seats) : group i = group j := by
      apply distinct
      exact Classical.byContradiction fun ne => single ⟨i,hi,j,hj,ne⟩
    have nd : (seats.map localIndex).Nodup := by
      clear admitted four single
      induction seats with
      | nil => simp
      | cons i rest ih =>
        obtain ⟨absent,tail⟩ := List.nodup_cons.mp unique
        refine List.nodup_cons.mpr ⟨?_,?_⟩
        · intro bad
          obtain ⟨j,hj,eq⟩ := List.mem_map.mp bad
          have equal := (slotUnique j i (same j (List.mem_cons_of_mem _ hj) i List.mem_cons_self)
            false false eq).1
          exact absent (equal ▸ hj)
        · exact ih tail (fun j hj k hk => same j (List.mem_cons_of_mem _ hj) k (List.mem_cons_of_mem _ hk))
    have sub : seats.map localIndex ⊆ [0,1,2] := by
      intro j mem
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp mem
      exact (show ∀ x : Seat, localIndex x ∈ [0,1,2] by decide) i
    have len := nd.length_le_of_subset sub
    simp only [List.length_map,List.length_cons,List.length_nil] at len
    omega

end Foundra.AuraProvenanceEarned
