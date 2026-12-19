import Foundra.AuraProvenanceAudit

/-! Settlement must withstand every set of four exposed pairs and every
    set confined to two of the three enrolled groups. Both alternatives
    are fixed at admission. Callers cannot omit an inconvenient scenario. -/
set_option warningAsError true
set_option maxHeartbeats 600000
namespace Foundra.AuraEnforce.Model
open AuraProvenanceIndependence
open AuraObserveMarket (outcome resolve errors)


def clean (r : List UInt64) (t : UInt64) : Bool :=
  r.all (fun v => v == 0 || v == t)

def compatible (r : List UInt64) (t : UInt64) : Bool :=
  decide (errors r t ≤ 4) || clean (r.take 3) t ||
    clean ((r.drop 3).take 3) t || clean (r.drop 6) t

def accepted (r : List UInt64) : Bool :=
  let w := resolve r
  w != 0 && (compatible r 2 == (w == 2)) &&
    (compatible r 3 == (w == 3)) && (compatible r 6 == (w == 6))

variable {xs : List Seat} {r : List UInt64} {t : UInt64} {bad : List Nat}
    {f : Seat → UInt64} {p : Seat → Report} {signed : Nat → Seat → Report → Prop}

theorem correct (ok : accepted r = true) (real : outcome t)
    (cover : compatible r t = true) : resolve r = t := by
  simp only [accepted,Bool.and_eq_true,beq_iff_eq] at ok
  rcases real with rfl | rfl | rfl
  · exact beq_iff_eq.mp (ok.1.1.2.symm.trans cover)
  · exact beq_iff_eq.mp (ok.1.2.symm.trans cover)
  · exact beq_iff_eq.mp (ok.2.symm.trans cover)

/-- A common failure is in scope if it exposes at most four seats
    anywhere, or if at least one enrolled group has no exposed pair. -/
def scope (ys : List Seat) : Bool :=
  decide (ys.length ≤ 4) || ys.all (fun s => s.group != 0) ||
    ys.all (fun s => s.group != 1) || ys.all (fun s => s.group != 2)

theorem scopeIff {ys : List Seat} : scope ys = true ↔
    ys.length ≤ 4 ∨ ∃ g : Fin 3, ∀ s ∈ ys, s.group ≠ g := by
  simp only [scope,Bool.or_eq_true,decide_eq_true_eq,List.all_eq_true,bne_iff_ne]
  constructor
  · rintro (((n | a) | b) | c)
    · exact .inl n
    · exact .inr ⟨0,a⟩
    · exact .inr ⟨1,b⟩
    · exact .inr ⟨2,c⟩
  · rintro (n | ⟨g,h⟩)
    · exact .inl (.inl (.inl n))
    have cases : g = 0 ∨ g = 1 ∨ g = 2 := by omega
    rcases cases with rfl | rfl | rfl
    · exact .inl (.inl (.inr h))
    · exact .inl (.inr h)
    · exact .inr h

def disagreement (f : Seat → UInt64) (t : UInt64) (s : Seat) :=
  f s != 0 && f s != t

private theorem errLen (nz : t ≠ 0) :
    errors (xs.map f) t = (xs.filter (disagreement f t)).length := by
  unfold errors
  induction xs with
  | nil => rfl
  | cons a tail ih =>
    simp only [List.map_cons,List.length_cons,List.length_map,List.count_cons,beq_iff_eq,List.filter_cons,
      disagreement,Bool.and_eq_true,bne_iff_ne] at *
    by_cases h : f a = 0
    · simp only [h,Ne,not_true_eq_false,false_and,↓reduceIte,Ne.symm nz]
      omega
    by_cases k : f a = t
    · simp only [k,Ne,not_true_eq_false,and_false,↓reduceIte,nz]
      omega
    have cap : (tail.map f).count 0 + (tail.map f).count t ≤ (tail.map f).length := by
      clear ih
      induction tail with
      | nil => simp
      | cons b us rec =>
        simp only [List.map_cons,List.length_cons,List.count_cons,beq_iff_eq]
        split <;> split <;> first | omega | grind
    rw [List.length_map] at cap
    simp only [h,k,Ne,not_false_eq_true,true_and,↓reduceIte,List.length_cons]
    omega

private theorem grouped {xs : List Seat} (h : Roster xs) :
    (clean ((xs.map f).take 3) t = true ∨
      clean (((xs.map f).drop 3).take 3) t = true ∨
      clean ((xs.map f).drop 6) t = true) ↔
    ∃ g : Fin 3, ∀ s ∈ xs.filter (disagreement f t), s.group ≠ g := by
  have gd := h.grouped
  unfold groups at gd
  obtain ⟨a,_,rfl,ha,gd⟩ := List.map_eq_cons_iff.mp gd
  obtain ⟨b,_,rfl,hb,gd⟩ := List.map_eq_cons_iff.mp gd
  obtain ⟨c,_,rfl,hc,gd⟩ := List.map_eq_cons_iff.mp gd
  obtain ⟨d,_,rfl,hd,gd⟩ := List.map_eq_cons_iff.mp gd
  obtain ⟨e,_,rfl,he,gd⟩ := List.map_eq_cons_iff.mp gd
  obtain ⟨i,_,rfl,hi,gd⟩ := List.map_eq_cons_iff.mp gd
  obtain ⟨j,_,rfl,hj,gd⟩ := List.map_eq_cons_iff.mp gd
  obtain ⟨k,_,rfl,hk,gd⟩ := List.map_eq_cons_iff.mp gd
  obtain ⟨l,rfl,hl⟩ := List.map_eq_singleton_iff.mp gd
  have splitThree (P : Fin 3 → Prop) : (∃ i, P i) ↔ P 0 ∨ P 1 ∨ P 2 := by
    constructor
    · rintro ⟨g,hg⟩
      have all : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2 := by decide
      rcases all g with rfl|rfl|rfl <;> simp [hg]
    · rintro (x|x|x)
      · exact ⟨0,x⟩
      · exact ⟨1,x⟩
      · exact ⟨2,x⟩
  have dis (g : Fin 3) (ys : List Seat) :
      (∀ s ∈ ys.filter (disagreement f t), s.group ≠ g) ↔
      (∀ s ∈ ys, s.group = g → f s = 0 ∨ f s = t) := by
    simp only [List.mem_filter,disagreement,Bool.and_eq_true,bne_iff_ne]
    grind
  rw [splitThree,dis,dis,dis]
  simp [clean,ha,hb,hc,hd,he,hi,hj,hk,hl,List.take_succ_cons,List.drop_succ_cons]

theorem compatibleIff (h : Roster xs) (nz : t ≠ 0) :
    compatible (xs.map f) t = true ↔ scope (xs.filter (disagreement f t)) = true := by
  simp only [scopeIff,compatible,Bool.or_eq_true,decide_eq_true_eq,or_assoc,errLen nz,grouped h]

private theorem nzOfOutcome (h : outcome t) : t ≠ 0 := by
  rcases h with rfl|rfl|rfl <;> decide

/-- Collapse a pair-fault scenario to the actual disagreeing rows.
    Empty rows contribute no support and introduce no contradictions. -/
theorem permittedCompatible (h : Roster xs) (real : outcome t)
    (ok : Permitted xs bad t f) (cover : scope (vulnerable xs bad) = true) :
    compatible (xs.map f) t = true := by
  apply (compatibleIff h (nzOfOutcome real)).mpr
  have sub : xs.filter (disagreement f t) ⊆ vulnerable xs bad := by
    intro s hs
    obtain ⟨member,diff⟩ := List.mem_filter.mp hs
    simp only [disagreement,Bool.and_eq_true,bne_iff_ne] at diff
    refine List.mem_filter.mpr ⟨member,?_⟩
    cases fail : both bad s with
    | true => rfl
    | false =>
      rcases ok s member fail with z | a
      · exact (diff.1 z).elim
      · exact (diff.2 a).elim
  rw [scopeIff] at cover ⊢
  rcases cover with small|⟨g,cleanGroup⟩
  · rw [← errLen (nzOfOutcome real)]
    exact .inl (Nat.le_trans (errorBound ok) small)
  · exact .inr ⟨g,fun _ member => cleanGroup _ (sub member)⟩

theorem pairedCorrect (h : Roster xs) (auth : Paired xs p signed)
    (sound : Direct bad t signed) (real : outcome t)
    (cover : (vulnerable xs bad).length ≤ 4 ∨
      ∃ g : Fin 3, ∀ s ∈ vulnerable xs bad, s.group ≠ g)
    (captured : r = xs.map fun s => (p s).value) (ok : accepted r = true) :
    resolve r = t := by
  apply correct ok real
  rw [captured]
  exact permittedCompatible h real (dualControl auth sound) (scopeIff.mpr cover)

/-- Enumerate key sets only in the specification. The program checks
    three outcomes in linear time instead of enumerating subsets. -/
def subsets : List Seat → List (List Seat)
  | [] => [[]]
  | s :: ys =>
    let rest := subsets ys
    rest ++ rest.map (s :: ·)

def risks (xs : List Seat) : AuraProvenance.Audit.Scenarios :=
  ((subsets xs).map keys).filter (fun d => scope (vulnerable xs d))

private theorem memSubsets (xs : List Seat) (q : Seat → Bool) :
    xs.filter q ∈ subsets xs := by
  induction xs with
  | nil => simp [subsets]
  | cons a xs ih =>
    rw [List.filter_cons,subsets]
    split
    · exact List.mem_append_right _ (List.mem_map_of_mem ih)
    · exact List.mem_append_left _ ih

private theorem credentialUnique (h : Roster xs) {a b : Seat}
    (ha : a ∈ xs) (hb : b ∈ xs) (eq : a.credential = b.credential) : a = b := by
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp ha
  obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp hb
  have distinct := (List.nodup_append.mp h.disjoint).1
  have small : i < (xs.map Seat.credential).length := by simpa
  have other : j < (xs.map Seat.credential).length := by simpa
  have eqIJ : i = j := distinct.getElem_inj (hi := small) (hj := other) |>.mp
    (by simpa only [List.getElem_map] using eq)
  subst j
  rfl

private theorem affected (h : Roster xs) (q : Seat → Bool) :
    vulnerable xs (keys (xs.filter q)) = xs.filter q := by
  apply List.filter_congr
  intro s member
  apply Bool.eq_iff_iff.mpr
  simp only [both,decide_eq_true_eq]
  constructor
  · rintro ⟨cred,_⟩
    rcases List.mem_append.mp cred with c|z
    · obtain ⟨a,ha,eq⟩ := List.mem_map.mp c
      obtain ⟨ha,hit⟩ := List.mem_filter.mp ha
      rw [← credentialUnique h ha member eq]
      exact hit
    · obtain ⟨a,ha,eq⟩ := List.mem_map.mp z
      have separate := (List.nodup_append.mp h.disjoint).2.2
      exact (separate _ (List.mem_map_of_mem member) _
        (List.mem_map_of_mem (List.mem_filter.mp ha).1) eq.symm).elim
  · intro hit
    have listed : s ∈ xs.filter q := List.mem_filter.mpr ⟨member,hit⟩
    exact ⟨List.mem_append_left _ (List.mem_map_of_mem listed),
      List.mem_append_right _ (List.mem_map_of_mem listed)⟩

theorem candidates (h : Roster xs) :
    t ∈ AuraProvenance.Audit.candidates xs f (risks xs) ↔
    outcome t ∧ compatible (xs.map f) t = true := by
  rw [AuraProvenance.Audit.candidatesIff]
  constructor
  · rintro ⟨real,small|⟨d,mem,ok⟩⟩
    · refine ⟨real,?_⟩
      simp only [compatible,Bool.or_eq_true,decide_eq_true_eq]
      exact .inl (.inl (.inl (by omega)))
    · exact ⟨real,permittedCompatible h real ok (List.mem_filter.mp mem).2⟩
  · rintro ⟨real,good⟩
    let q := disagreement f t
    let d := keys (xs.filter q)
    have membership : d ∈ risks xs := by
      unfold risks
      refine List.mem_filter.mpr ⟨List.mem_map_of_mem (memSubsets xs q),?_⟩
      unfold d
      rw [affected h]
      exact (compatibleIff h (nzOfOutcome real)).mp good
    refine ⟨real,.inr ⟨d,membership,?_⟩⟩
    intro s member safe
    apply Classical.byContradiction
    intro fail
    have mismatch : s ∈ xs.filter q := by
      apply List.mem_filter.mpr
      refine ⟨member,?_⟩
      simp only [q,disagreement,Bool.and_eq_true,bne_iff_ne]
      grind
    rw [← affected h] at mismatch
    exact Bool.false_ne_true (safe.symm.trans (List.mem_filter.mp mismatch).2)

theorem resolvedOutcome (nine : r.length = 9) (done : resolve r ≠ 0) : outcome (resolve r) := by
  rw [AuraObserveMarket.rule nine] at done ⊢
  split
  · exact .inl rfl
  split
  · exact .inr (.inl rfl)
  split
  · exact .inr (.inr rfl)
  · grind

theorem acceptedIff (nine : r.length = 9) :
    accepted r = true ↔ outcome (resolve r) ∧ compatible r (resolve r) = true ∧
      ∀ t, outcome t → compatible r t = true → resolve r = t := by
  constructor
  · intro ok
    have eq := ok
    simp only [accepted,Bool.and_eq_true,beq_iff_eq,bne_iff_ne] at eq
    have real := resolvedOutcome nine eq.1.1.1
    refine ⟨real,?_,fun _ h => correct ok h⟩
    rcases real with y|n|a
    · rw [y]
      exact eq.1.1.2.trans (beq_iff_eq.mpr y)
    · rw [n]
      exact eq.1.2.trans (beq_iff_eq.mpr n)
    · rw [a]
      exact eq.2.trans (beq_iff_eq.mpr a)
  · rintro ⟨real,yes,unique⟩
    have test (t : UInt64) (ht : outcome t) : compatible r t = (resolve r == t) := by
      apply Bool.eq_iff_iff.mpr
      rw [beq_iff_eq]
      exact ⟨unique _ ht, fun eq => eq ▸ yes⟩
    simp only [accepted,Bool.and_eq_true,beq_iff_eq,bne_iff_ne]
    exact ⟨⟨⟨nzOfOutcome real, test 2 (.inl rfl)⟩,
      test 3 (.inr (.inl rfl))⟩, test 6 (.inr (.inr rfl))⟩

/-- The compact on-chain predicate is exactly the earlier advisory
    audit for all the in-scope signing-path failures, including every
    four-seat subset and all unions of two admitted groups. -/
theorem auditIff (h : Roster xs) :
    accepted (xs.map f) = true ↔ AuraProvenance.Audit.approve xs f (risks xs)
      (resolve (xs.map f)) = true := by
  rw [acceptedIff (by rw [List.length_map,size h]),AuraProvenance.Audit.approveIff]
  simp only [← AuraProvenance.Audit.candidatesIff,candidates h]
  grind

theorem sharedBlocked :
    resolve [3,3,3,3,2,2,2,0,0] = 3 ∧
    compatible [3,3,3,3,2,2,2,0,0] 2 = true ∧
    compatible [3,3,3,3,2,2,2,0,0] 3 = true ∧
    accepted [3,3,3,3,2,2,2,0,0] = false := by decide

theorem twoGroupsBlocked :
    errors [3,3,3,3,3,3,2,2,2] 2 > 4 ∧
    resolve [3,3,3,3,3,3,2,2,2] = 3 ∧
    compatible [3,3,3,3,3,3,2,2,2] 2 = true ∧
    accepted [3,3,3,3,3,3,2,2,2] = false := by decide

theorem distributedSupport :
    accepted [3,3,2,3,2,2,2,0,0] = false ∧
    accepted [3,3,2,3,2,2,2,2,0] = true ∧
    resolve [3,3,2,3,2,2,2,2,0] = 2 := by decide

end Foundra.AuraEnforce.Model
