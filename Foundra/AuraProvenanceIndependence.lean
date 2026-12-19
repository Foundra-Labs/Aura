import Foundra.AuraObserveTally

/-! Conditional independence of paired observation paths.

For one market and its ordered roster, identifiers below are exact labels
for public bytes (e.g. a P-256 x-coordinate interpreted as a natural).
The caller supplies the correspondence to the journal and normalized
score rows. No assumption equates different labels with different people.
An unsound path can include a sincere signer relying on a faulty upstream.
-/
set_option warningAsError true
namespace Foundra.AuraProvenanceIndependence
open AuraObserveMarket (errors resolve outcome correct available rows ruling)
open DirectRange (paidYes paidNo)
open LeanSVM (SvmState AccountView)

structure Seat where
  wallet : Nat
  credential : Nat
  sensor : Nat
  enrollment : Nat
  group : Fin 3

structure Report where
  sample : Nat
  receipt : Nat
  value : UInt64   -- zero means no published row

def keys (xs : List Seat) : List Nat :=
  xs.map Seat.credential ++ xs.map Seat.sensor

def groups : List (Fin 3) := [0,0,0,1,1,1,2,2,2]

structure Roster (xs : List Seat) : Prop where
  grouped : xs.map Seat.group = groups
  wallets : (xs.map Seat.wallet).Nodup
  enrollments : (xs.map Seat.enrollment).Nodup
  disjoint : (keys xs).Nodup

def posted (xs : List Seat) (p : Seat → Report) :=
  xs.filter fun s => (p s).value != 0

structure Provenance (xs : List Seat) (p : Seat → Report) : Prop extends Roster xs where
  samples : ((posted xs p).map fun s => (p s).sample).Nodup
  receipts : ((posted xs p).map fun s => (p s).receipt).Nodup

/-- The same event, terms and full attestation are implicit in the
    predicate for one fixed market. Signer roles are not interchangeable. -/
def Paired (xs : List Seat) (p : Seat → Report) (signed : Nat → Seat → Report → Prop) : Prop :=
  ∀ s ∈ xs, (p s).value ≠ 0 →
    signed s.credential s (p s) ∧ signed s.sensor s (p s)

/-- Independent observation is an external premise: every key outside
    the failure set refuses to endorse an incorrect final classification.
    This condition does not force a key to publish. -/
def Direct (bad : List Nat) (w : UInt64) (signed : Nat → Seat → Report → Prop) : Prop :=
  ∀ k, k ∉ bad → ∀ s r, signed k s r → r.value = w

def both (bad : List Nat) (s : Seat) : Bool :=
  decide (s.credential ∈ bad ∧ s.sensor ∈ bad)

def vulnerable (xs : List Seat) (bad : List Nat) := xs.filter (both bad)

/-- Maximal set of normalized responses allowed by that failure model.
    An unexposed pair can abstain or agree with the true classification. -/
def Permitted (xs : List Seat) (bad : List Nat) (w : UInt64) (f : Seat → UInt64) : Prop :=
  ∀ s ∈ xs, both bad s = false → f s = 0 ∨ f s = w

variable {xs : List Seat} {bad : List Nat} {w : UInt64} {f : Seat → UInt64}
  {p : Seat → Report} {signed : Nat → Seat → Report → Prop}

theorem size (h : Roster xs) : xs.length = 9 := by
  have n := congrArg List.length h.grouped
  rw [List.length_map] at n
  exact n

theorem dualControl (auth : Paired xs p signed) (sound : Direct bad w signed) :
    Permitted xs bad w (fun s => (p s).value) := by
  intro s member healthy
  by_cases empty : (p s).value = 0
  · exact .inl empty
  obtain ⟨left,right⟩ := auth s member empty
  right
  by_cases lost : s.credential ∈ bad
  · have other : s.sensor ∉ bad := fun also =>
      Bool.false_ne_true (healthy.symm.trans (decide_eq_true ⟨lost,also⟩))
    exact sound _ other _ _ right
  · exact sound _ lost _ _ left

theorem distinctCosts (h : Roster xs) {ys : List Seat} (sub : ys.Sublist xs)
    (affected : ∀ s ∈ ys, both bad s = true) :
    (keys ys).Nodup ∧ keys ys ⊆ bad ∧ (keys ys).length = 2 * ys.length := by
  refine ⟨h.disjoint.sublist ((sub.map Seat.credential).append (sub.map Seat.sensor)),?_,?_⟩
  · intro k hk
    unfold both at affected
    rcases List.mem_append.mp hk with a|b
    · obtain ⟨s,hs,rfl⟩ := List.mem_map.mp a
      exact (of_decide_eq_true (affected s hs)).1
    · obtain ⟨s,hs,rfl⟩ := List.mem_map.mp b
      exact (of_decide_eq_true (affected s hs)).2
  · simp only [keys,List.length_append,List.length_map,Nat.two_mul]

/-- The exact matching matters, even if many individual paths are bad.
    Every exposed pair consumes two identifiers that no other pair uses. -/
theorem matching (h : Roster xs) :
    2 * (vulnerable xs bad).length ≤ bad.length := by
  have sub : (vulnerable xs bad).Sublist xs := List.filter_sublist
  obtain ⟨unique,inside,cost⟩ := distinctCosts (bad := bad) h sub (fun _ hs => (List.mem_filter.mp hs).2)
  have bound := unique.length_le_of_subset inside
  rwa [cost] at bound

theorem cappedGroup (h : Roster xs) {ys : List Seat} (sub : ys.Sublist xs) (g : Fin 3)
    (one : ∀ s ∈ ys, s.group = g) : ys.length ≤ 3 := by
  have cnt := (sub.map Seat.group).count_le g
  have all : (ys.map Seat.group).count g =
      (ys.map Seat.group).length := by
    apply List.count_eq_length.mpr
    intro b hb
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hb
    exact (one s hs).symm
  rw [all,List.length_map,h.grouped] at cnt
  have cap : ∀ i : Fin 3, groups.count i = 3 := by decide
  exact (cap g) ▸ cnt

theorem errorBound (ok : Permitted xs bad w f) :
    errors (xs.map f) w ≤ (vulnerable xs bad).length := by
  unfold errors vulnerable
  induction xs with
  | nil => simp
  | cons s tail ih =>
    have rest := ih (fun t ht => ok t (by simp [ht]))
    simp only [List.map_cons,List.length_cons,List.count_cons,beq_iff_eq,List.filter_cons]
    cases hs : both bad s
    · rcases ok s (by simp) hs with eq|eq <;> rw [eq] <;>
        simp only [Bool.false_eq_true,↓reduceIte] <;> omega
    · simp only [↓reduceIte,List.length_cons]
      omega

/-- Sharp condition for every submission pattern at a fixed failure set.
    The converse constructs the allowed pattern where only exposed pairs
    publish, all choosing the wrong side. It does not forge any signature. -/
theorem exactBoundary (h : Roster xs) :
    (∀ t : UInt64, outcome t → ∀ g, Permitted xs bad t g →
      resolve (xs.map g) ≠ 0 → resolve (xs.map g) = t) ↔
    (vulnerable xs bad).length ≤ 3 := by
  constructor
  · intro safe
    apply Classical.byContradiction
    intro tooMany
    let g := fun s => if both bad s then paidNo else (0 : UInt64)
    have allowed : Permitted xs bad paidYes g := by
      intro s _ healthy
      exact .inl (by simp [g,healthy])
    have onlyNo : Permitted xs [] paidNo g := by
      intro s _ _
      unfold g
      split <;> simp
    have many : 4 ≤ (xs.map g).count paidNo := by
      have occ : (xs.map g).count paidNo = (vulnerable xs bad).length := by
        rw [List.count_eq_countP,List.countP_map,List.countP_eq_length_filter]
        have test : ((fun n => n == paidNo) ∘ g) = both bad := by
          funext s
          cases eq : both bad s <;> simp [g,eq,paidNo]
        rw [test]
        rfl
      omega
    have none : (vulnerable xs []).length = 0 := by simp [vulnerable,both]
    have wrong : resolve (xs.map g) = paidNo :=
      AuraObserveMarket.enough (by rw [List.length_map,size h]) (.inr (.inl rfl))
        (Nat.le_trans (errorBound onlyNo) (by omega)) many
    have right := safe paidYes (.inl rfl) g allowed (by rw [wrong]; decide)
    exact (show paidNo ≠ paidYes by decide) (wrong.symm.trans right)
  · intro bound t valid g ok done
    exact correct (by rw [List.length_map,size h]) valid
      (Nat.le_trans (errorBound ok) bound) done

/-- A false certificate exhibits at least eight distinct unsound paths.
    The actual certificate signers span at least two declared groups. -/
theorem falseCertificate (h : Provenance xs p) (auth : Paired xs p signed)
    (sound : Direct bad w signed)
    (done : resolve (xs.map fun s => (p s).value) ≠ 0)
    (wrong : resolve (xs.map fun s => (p s).value) ≠ w) :
    let selected := resolve (xs.map fun s => (p s).value)
    let members := xs.filter fun s => (p s).value == selected
    4 ≤ members.length ∧ (keys members).Nodup ∧ keys members ⊆ bad ∧
    8 ≤ (keys members).length ∧ ∀ g : Fin 3, ¬ ∀ s ∈ members, s.group = g := by
  let report := fun s => (p s).value
  let v := resolve (xs.map report)
  let members := xs.filter fun s => report s == v
  have count : 4 ≤ (xs.map report).count v := by
    have n : (xs.map report).length = 9 := by rw [List.length_map,size h.toRoster]
    change resolve (xs.map report) ≠ 0 at done
    unfold v
    rw [AuraObserveMarket.rule n] at done ⊢
    split <;> grind
  rw [List.count_eq_countP,List.countP_map,List.countP_eq_length_filter] at count
  change 4 ≤ members.length at count
  have sub : members.Sublist xs := List.filter_sublist
  have affected (s : Seat) (hs : s ∈ members) : both bad s = true := by
    obtain ⟨member,matchValue⟩ := List.mem_filter.mp hs
    have eq : (p s).value = v := beq_iff_eq.mp matchValue
    cases healthy : both bad s with
    | false =>
      rcases dualControl auth sound s member healthy with zero|actual
      · exact (done (eq.symm.trans zero)).elim
      · exact (wrong (eq.symm.trans actual)).elim
    | true => rfl
  obtain ⟨unique,inside,cost⟩ := distinctCosts h.toRoster sub affected
  refine ⟨count,unique,inside,?_,?_⟩
  · change 8 ≤ (keys members).length
    omega
  · intro g one
    have cap := cappedGroup h.toRoster sub g one
    omega

theorem settlement {s : SvmState} {e : AccountView}
    (h : Provenance xs p) (auth : Paired xs p signed) (sound : Direct bad w signed)
    (real : outcome w) (captured : rows s e = xs.map fun seat => (p seat).value)
    (cap : (vulnerable xs bad).length ≤ 3 ∨ bad.length ≤ 7 ∨
      ∃ g, ∀ s ∈ vulnerable xs bad, s.group = g) :
    (ruling s e ≠ 0 → ruling s e = w) ∧
    ((rows s e).count 0 ≤ 2 → ruling s e = w) := by
  have limit : (vulnerable xs bad).length ≤ 3 := by
    rcases cap with bound|bound|⟨g,one⟩
    · exact bound
    · have cost := matching (bad := bad) h.toRoster
      omega
    · exact cappedGroup h.toRoster List.filter_sublist g one
  have safe := dualControl auth sound
  have bounded : errors (rows s e) w ≤ 3 := by
    rw [captured]
    exact Nat.le_trans (errorBound safe) limit
  exact ⟨correct rfl real bounded,available rfl real bounded⟩

/-! Physical independence is not a fact about public bytes. The same
    roster, evidence labels, signed statements, earned history and proof
    checks may appear in two worlds. Anonymous auxiliary data can encode
    the entire cryptographic transcript, with arbitrary additional checks. -/

def demoSeat (i : Nat) : Seat :=
  ⟨100+i,200+i,300+i,400+i,⟨i/3 % 3,Nat.mod_lt _ (by decide)⟩⟩

def demo : List Seat := (List.range 9).map demoSeat

def demoReport (s : Seat) : Report :=
  ⟨500+s.wallet,600+s.wallet,paidYes⟩

def Separate (source : Nat → Nat) : Prop :=
  (demo.map fun s => source s.sensor).Nodup

theorem sameTranscript :
    Provenance demo demoReport ∧ Separate id ∧ ¬ Separate (fun _ => 0) ∧
    resolve (demo.map fun s => (demoReport s).value) = paidYes := by
  refine ⟨⟨⟨?_,?_,?_,?_⟩,?_,?_⟩,?_,?_,?_⟩
  all_goals first | decide | unfold Separate; decide

theorem noPhysicalTest {Extra : Type} (publicData : Extra)
    (test : List Seat → (Seat → Report) → Extra → Bool) :
    ¬ ∀ source, test demo demoReport publicData = true ↔ Separate source := by
  intro decideAll
  exact sameTranscript.2.2.1 ((decideAll _).mp ((decideAll id).mpr sameTranscript.2.1))

/-- Two interpretations of exactly the same authenticated public record.
    In one interpretation the event was Yes. In the other all signing
    paths depend on the same incorrect upstream and the event was No. -/
theorem copiedFeed :
    ∃ endorsed, Provenance demo demoReport ∧ Paired demo demoReport endorsed ∧
      Direct [] paidYes endorsed ∧ Direct (keys demo) paidNo endorsed ∧
      resolve (demo.map fun s => (demoReport s).value) ≠ paidNo := by
  refine ⟨fun k _ r => k ∈ keys demo ∧ r.value = paidYes,
    sameTranscript.1,?_,?_,?_,?_⟩
  · intro s member _
    exact ⟨⟨List.mem_append.mpr (.inl (List.mem_map.mpr ⟨s,member,rfl⟩)),rfl⟩,
      ⟨List.mem_append.mpr (.inr (List.mem_map.mpr ⟨s,member,rfl⟩)),rfl⟩⟩
  · exact fun _ _ _ _ sig => sig.2
  · exact fun _ outside _ _ sig => (outside sig.1).elim
  · rw [sameTranscript.2.2.2]
    decide

/-- Compromise of every credential alone cannot create a false
    certificate if all sensors remain sound. Four full pairs suffice. -/
theorem pairExamples :
    (vulnerable demo (demo.map Seat.credential)).length = 0 ∧
    (vulnerable demo (keys (demo.take 4))).length = 4 ∧
    resolve (demo.map fun s => if both (keys (demo.take 4)) s then paidNo else 0) = paidNo := by
  decide

end Foundra.AuraProvenanceIndependence
