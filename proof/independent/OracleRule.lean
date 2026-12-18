import Foundra.AuraSportsOracle
import Foundra.AuraBlockOracle
import Outcomes

/-! Reference policy at the dispute deadline, not part of the V5 executable.
    Callers supply the locked terms and the complete, externally authenticated
    set of applicable records. The verifier authenticating the source, chain,
    content digest, finality and terms commitment is outside this model.
    The theorems concern the submitted observations, not real-world truth. -/
set_option warningAsError true
open LeanSVM LeanSVM.Verify
namespace Foundra.AuraIndependentMarket.OracleRule
open DirectRange (paidYes paidNo)
open AuraChallengeMarket (refundedDispute ReviewQuorum)

structure Evidence (α : Type) where
  digest : Pubkey
  observation : α
  deriving DecidableEq

variable {α : Type}

/-- Exactly one distinct record, with byte-identical repeats allowed.
    Any difference in the typed content or its authenticated digest is a conflict. -/
def Sole (xs : List (Evidence α)) (o : Evidence α) : Prop :=
  o ∈ xs ∧ ∀ p ∈ xs, p = o

variable [DecidableEq α]

def unique : List (Evidence α) → Option (Evidence α)
  | [] => none
  | o :: tail => if tail.all (fun p => decide (p = o)) then some o else none

theorem uniqueIff (xs : List (Evidence α)) (o : Evidence α) :
    unique xs = some o ↔ Sole xs o := by
  cases xs with
  | nil => simp [unique,Sole]
  | cons head tail =>
    simp only [unique,List.all_eq_true,decide_eq_true_eq]
    constructor
    · intro h
      split at h
      · rename_i all
        cases h
        exact ⟨List.mem_cons_self,fun x hx => (List.mem_cons.mp hx).elim id (all x)⟩
      · contradiction
    · rintro ⟨_,all⟩
      have eq := all head List.mem_cons_self
      subst o
      rw [ite_eq_left (fun p hp => all p (List.mem_cons_of_mem _ hp))]

/-- True and false denote definite predictions. None cannot choose a winner. -/
def code (answer : Option Bool) : UInt64 :=
  match answer with
  | some true => paidYes
  | some false => paidNo
  | none => refundedDispute

def decideResult (rule : α → Option Bool) (xs : List (Evidence α)) : UInt64 :=
  code ((unique xs).bind (fun o => rule o.observation))

theorem resultIff (rule : α → Option Bool) (xs : List (Evidence α)) (b : Bool) :
    decideResult rule xs = code (some b) ↔
    ∃ o, Sole xs o ∧ rule o.observation = some b := by
  have inj (a c : Option Bool) : code a = code c ↔ a = c := by
    cases a with
    | none => cases c with
      | none => decide
      | some b => cases b <;> decide
    | some a => cases c with
      | none => cases a <;> decide
      | some b => cases a <;> cases b <;> decide
  simp only [decideResult,inj,Option.bind_eq_some_iff,uniqueIff]

theorem refundIff (rule : α → Option Bool) (xs : List (Evidence α)) :
    decideResult rule xs = refundedDispute ↔
      ¬ ∃ o b, Sole xs o ∧ rule o.observation = some b := by
  constructor
  · rintro same ⟨o,b,one,ok⟩
    have h := (resultIff rule xs b).mpr ⟨o,one,ok⟩
    rw [same] at h
    cases b <;> contradiction
  · intro missing
    unfold decideResult
    cases eq : unique xs with
    | none => rfl
    | some o =>
      simp only [Option.bind_some]
      cases out : rule o.observation with
      | none => rfl
      | some b => exact (missing ⟨o,b,(uniqueIff xs o).mp eq,out⟩).elim

theorem conflictRefund (rule : α → Option Bool) {xs : List (Evidence α)}
    {p q : Evidence α} (left : p ∈ xs) (right : q ∈ xs) (different : p ≠ q) :
    decideResult rule xs = refundedDispute := by
  rw [refundIff]
  rintro ⟨_,_,⟨_,all⟩,_⟩
  exact different ((all p left).trans (all q right).symm)

/-- Optional reference check on the actual review slots. In V5 a matching
    pair alone is sufficient. Here a pair must also agree with the unique
    authenticated observation, including its digest and the rule-derived side. -/
private instance reviewDecidable (s : SvmState) (v : UInt64) (d : Pubkey) :
    Decidable (ReviewQuorum Seal.data s v d) := by
  unfold ReviewQuorum AuraProofMarket.HasQuorum
  infer_instance

def checked (s : SvmState) (rule : α → Option Bool) (xs : List (Evidence α)) : UInt64 :=
  match unique xs with
  | none => refundedDispute
  | some o =>
    let v := decideResult rule xs
    if ReviewQuorum Seal.data s v o.digest then v else refundedDispute

theorem checkedIff (s : SvmState) (rule : α → Option Bool) (xs : List (Evidence α)) (b : Bool) :
    checked s rule xs = code (some b) ↔
      decideResult rule xs = code (some b) ∧
      ∃ o, Sole xs o ∧ ReviewQuorum Seal.data s (code (some b)) o.digest := by
  have different : refundedDispute ≠ code (some b) := by cases b <;> decide
  constructor
  · intro h
    unfold checked at h
    cases eq : unique xs with
    | none =>
      rw [eq] at h
      exact (different h).elim
    | some o =>
      rw [eq] at h
      dsimp only at h
      split at h
      · rename_i q
        refine ⟨h,o,(uniqueIff xs o).mp eq,?_⟩
        rwa [← h]
      · contradiction
  · rintro ⟨h,o,one,q⟩
    simp only [checked,(uniqueIff xs o).mpr one,h,q,↓reduceIte]

theorem checkedAgrees (s : SvmState) (rule : α → Option Bool) (xs : List (Evidence α)) (b : Bool)
    (ok : checked s rule xs = code (some b)) :
    Payment.outcome s = code (some b) ∧ decideResult rule xs = code (some b) := by
  obtain ⟨e,_,_,q⟩ := (checkedIff s rule xs b).mp ok
  exact ⟨Payment.outcomeQuorum q,e⟩

/-- A mismatched ruling or digest, admissibility failure, missing or conflicting
    record, or lack of pair forces the reference check to return the stakes. -/
theorem checkedRefundIff (s : SvmState) (rule : α → Option Bool) (xs : List (Evidence α)) :
    checked s rule xs = refundedDispute ↔
      ¬ ∃ o b, Sole xs o ∧ rule o.observation = some b ∧
        ReviewQuorum Seal.data s (code (some b)) o.digest := by
  constructor
  · rintro refunded ⟨o,b,one,valid,q⟩
    have h := (checkedIff s rule xs b).mpr ⟨(resultIff rule xs b).mpr ⟨o,one,valid⟩,o,one,q⟩
    rw [refunded] at h
    cases b <;> contradiction
  · intro absent
    unfold checked
    cases eq : unique xs with
    | none => rfl
    | some o =>
      simp only [decideResult,eq,Option.bind_some]
      cases result : rule o.observation with
      | none => split <;> rfl
      | some b =>
        have invalid : ¬ ReviewQuorum Seal.data s (code (some b)) o.digest :=
          fun q => absent ⟨o,b,(uniqueIff xs o).mp eq,result,q⟩
        rw [ite_eq_right invalid]

namespace Sports
open AuraSportsOracle (Terms Observation validTerms agreesWithTerms)

def rule (t : Terms) (o : Observation) : Option Bool :=
  match AuraSportsOracle.evaluate t (some o) with
  | .yes => some true
  | .no => some false
  | _ => none

def Final (t : Terms) (o : Observation) : Prop :=
  validTerms t = true ∧ t.fixture = o.fixture ∧ t.notBefore ≤ o.publishedAt ∧
  o.publishedAt ≤ t.notAfter ∧ o.status = .finalResult ∧ o.winner ∈ t.fixture.participants

theorem yesIff (t : Terms) (xs : List (Evidence Observation)) :
    decideResult (rule t) xs = paidYes ↔
    ∃ o, Sole xs o ∧ Final t o.observation ∧ o.observation.winner = t.selection := by
  have eq (o : Observation) : rule t o = some true ↔
      AuraSportsOracle.evaluate t (some o) = .yes := by
    unfold rule
    cases AuraSportsOracle.evaluate t (some o) <;> decide
  rw [show paidYes = code (some true) from rfl,resultIff]
  simp only [eq,AuraSportsOracle.yesExactly,Final,AuraSportsOracle.exactFixtureAndWindow,and_assoc]

theorem noIff (t : Terms) (xs : List (Evidence Observation)) :
    decideResult (rule t) xs = paidNo ↔
    ∃ o, Sole xs o ∧ Final t o.observation ∧ o.observation.winner ≠ t.selection := by
  have eq (o : Observation) : rule t o = some false ↔
      AuraSportsOracle.evaluate t (some o) = .no := by
    unfold rule
    cases AuraSportsOracle.evaluate t (some o) <;> decide
  rw [show paidNo = code (some false) from rfl,resultIff]
  simp only [eq,AuraSportsOracle.noExactly,Final,AuraSportsOracle.exactFixtureAndWindow,and_assoc]

theorem noWrongAward (t : Terms) {xs : List (Evidence Observation)} {o : Evidence Observation}
    (present : o ∈ xs) :
    (decideResult (rule t) xs = paidYes → Final t o.observation ∧ o.observation.winner = t.selection) ∧
    (decideResult (rule t) xs = paidNo → Final t o.observation ∧ o.observation.winner ≠ t.selection) := by
  rw [yesIff,noIff]
  constructor <;> rintro ⟨p,⟨_,all⟩,ok⟩ <;> rwa [all _ present]

end Sports

namespace Block
structure Terms where
  genesis : Pubkey
  cutoff : UInt64
  minimumTransactions : UInt64

structure Observation where
  genesis : Pubkey
  blockHash : Pubkey
  finalizedThrough : UInt64
  slot : UInt64
  parent : UInt64
  transactions : UInt64
  deriving DecidableEq

def rule (t : Terms) (o : Observation) : Option Bool :=
  if t.genesis = o.genesis then
    match AuraBlockOracle.evaluate t.cutoff o.finalizedThrough o.slot o.parent
        o.transactions t.minimumTransactions with
    | some 1 => some true
    | some 2 => some false
    | _ => none
  else none

def Final (t : Terms) (o : Observation) : Prop :=
  t.genesis = o.genesis ∧ 0 < t.cutoff.toNat ∧
    t.cutoff.toNat + 63 ≤ o.finalizedThrough.toNat ∧ t.cutoff.toNat ≤ o.slot.toNat ∧
    o.slot.toNat ≤ t.cutoff.toNat + 63 ∧ o.parent.toNat < t.cutoff.toNat

theorem yesIff (t : Terms) (xs : List (Evidence Observation)) :
    decideResult (rule t) xs = paidYes ↔
    ∃ o, Sole xs o ∧ Final t o.observation ∧ t.minimumTransactions ≤ o.observation.transactions := by
  have eq (o : Observation) : rule t o = some true ↔
      t.genesis = o.genesis ∧ AuraBlockOracle.evaluate t.cutoff o.finalizedThrough o.slot o.parent
        o.transactions t.minimumTransactions = some 1 := by
    unfold rule
    split
    · split <;> grind
    · grind
  rw [show paidYes = code (some true) from rfl,resultIff]
  simp only [eq,AuraBlockOracle.evaluatesYesExactly,Final,AuraBlockOracle.validWindowExactly,and_assoc]

theorem noIff (t : Terms) (xs : List (Evidence Observation)) :
    decideResult (rule t) xs = paidNo ↔
    ∃ o, Sole xs o ∧ Final t o.observation ∧ o.observation.transactions < t.minimumTransactions := by
  have eq (o : Observation) : rule t o = some false ↔
      t.genesis = o.genesis ∧ AuraBlockOracle.evaluate t.cutoff o.finalizedThrough o.slot o.parent
        o.transactions t.minimumTransactions = some 2 := by
    unfold rule
    split
    · split <;> grind
    · grind
  rw [show paidNo = code (some false) from rfl,resultIff]
  simp only [eq,AuraBlockOracle.evaluatesNoExactly,Final,AuraBlockOracle.validWindowExactly,and_assoc]

theorem noWrongAward (t : Terms) {xs : List (Evidence Observation)} {o : Evidence Observation}
    (present : o ∈ xs) :
    (decideResult (rule t) xs = paidYes → Final t o.observation ∧
      t.minimumTransactions ≤ o.observation.transactions) ∧
    (decideResult (rule t) xs = paidNo → Final t o.observation ∧
      o.observation.transactions < t.minimumTransactions) := by
  rw [yesIff,noIff]
  constructor <;> rintro ⟨p,⟨_,all⟩,ok⟩ <;> rwa [all _ present]

end Block

end Foundra.AuraIndependentMarket.OracleRule
