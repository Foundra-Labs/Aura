import Foundra.AuraProvenanceJournal

/-! V9 journal guards. The predicates describe bytes actually inspected by
    the executable. Distinct stored identifiers do not prove independent
    people, instruments, or physical observations. -/
set_option warningAsError true
open LeanSVM LeanSVM.Verify
namespace Foundra.AuraProvenanceJournal.Proof

variable {data fresh sample old event journal program : Ptr} {i : UInt64}
  {s t : SvmState} {u : Unit}

private theorem existsUnit (p : Prop) : (∃ _ : Unit, p) ↔ p :=
  ⟨fun ⟨_,h⟩ => h, fun h => ⟨(),h⟩⟩

private theorem keyNe (p q : Ptr) (e : UInt64) (x : Unit) (a b : SvmState) :
    requireKeyNe p q e a = .ok x b ↔ readPubkey a p ≠ readPubkey a q ∧ b = a :=
  requireKeyNe_ok_iff ..

private theorem keyEq (p q : Ptr) (e : UInt64) (x : Unit) (a b : SvmState) :
    requireKeyEq p q e a = .ok x b ↔ readPubkey a p = readPubkey a q ∧ b = a :=
  requireKeyEq_ok_iff ..

private theorem nonDup (p : Ptr) (e : UInt64) (x : Unit) (a b : SvmState) :
    AccountView.requireNonDup p e a = .ok x b ↔ a.mem p = ABI.nonDupMarker ∧ b = a :=
  requireNonDup_ok_iff ..

theorem digestIff {p : Ptr} :
    ForecastMarket.requireDigest p s = .ok u t ↔ readPubkey s p ≠ Pubkey.zero ∧ t = s := by
  simp only [ForecastMarket.requireDigest, loadU64, rawLoadU64, bind, SolanaM.bind,
    require_ok_iff, UInt64.add_zero, bne_iff_ne, ne_eq, UInt64.or_eq_zero_iff,
    readPubkey, Pubkey.zero, Pubkey.mk.injEq, and_assoc]

def Linked (s : SvmState) (event journal program : Ptr) : Prop :=
  s.mem journal = ABI.nonDupMarker ∧
  readPubkey s (AccountView.ownerPtr journal) = readPubkey s program ∧
  s.readU64 (journal + ABI.accDataLenOffset) = size ∧
  s.readU64 (AccountView.dataPtr journal) = version ∧
  readPubkey s (AccountView.dataPtr journal + 8) = readPubkey s (AccountView.keyPtr event)

def Ready (s : SvmState) (event journal program : Ptr) : Prop :=
  Linked s event journal program ∧ s.readU64 (journal + (ABI.accDataOffset + 40)) = 9

theorem linkedIff :
    linked event journal program s = .ok u t ↔ Linked s event journal program ∧ t = s := by
  simp only [linked, Linked, ForecastMarket.requireOwnedAccount, AccountView.dataLen,
    bind_ok_iff, nonDup, keyEq, loadU64_ok_iff, rawLoadU64_ok_iff, UInt64.add_zero,
    require_ok_iff, beq_iff_eq, and_assoc, exists_and_left, exists_eq_left, existsUnit]

theorem readyIff :
    ready event journal program s = .ok u t ↔ Ready s event journal program ∧ t = s := by
  simp only [ready, Ready, AccountView.readDataU64, bind_ok_iff, linkedIff, rawLoadU64_ok_iff,
    require_ok_iff, beq_iff_eq, and_assoc, exists_and_left, exists_eq_left, existsUnit]

/-- Compare both x coordinates across both roles. The compression tag
    cannot give the same x coordinate another seat. -/
def Apart (s : SvmState) (fresh old : Ptr) : Prop :=
  readPubkey s fresh ≠ readPubkey s old ∧
  readPubkey s fresh ≠ readPubkey s (old + 40) ∧
  readPubkey s (fresh + 40) ≠ readPubkey s old ∧
  readPubkey s (fresh + 40) ≠ readPubkey s (old + 40) ∧
  readPubkey s (fresh + 80) ≠ readPubkey s (old + 80)

def Unused (s : SvmState) (sample old : Ptr) : Prop :=
  readPubkey s sample ≠ readPubkey s (old + 176) ∧
  readPubkey s (sample + 64) ≠ readPubkey s (old + 208)

theorem apartIff :
    apart fresh old s = .ok u t ↔ Apart s fresh old ∧ t = s := by
  simp only [apart, Apart, bind_ok_iff, keyNe, and_assoc, exists_and_left, exists_eq_left, existsUnit]

theorem unusedIff :
    unused sample old s = .ok u t ↔ Unused s sample old ∧ t = s := by
  simp only [unused, Unused, bind_ok_iff, keyNe, and_assoc, exists_and_left, exists_eq_left, existsUnit]

private theorem nine (p : UInt64 → Prop) :
    (∀ j : UInt64, j < 9 → p j) ↔
    p 0 ∧ p 1 ∧ p 2 ∧ p 3 ∧ p 4 ∧ p 5 ∧ p 6 ∧ p 7 ∧ p 8 := by
  constructor
  · intro all
    repeat' first | apply And.intro | exact all _ (by decide)
  · rintro ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8⟩ j hj
    have cases : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 := by
      have hj' : j.toNat < 9 := UInt64.lt_iff_toNat_lt.mp hj
      simp only [← UInt64.toNat_inj, UInt64.toNat_ofNat]
      omega
    rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption

def Credentials (s : SvmState) (data fresh : Ptr) : Prop :=
  readPubkey s fresh ≠ Pubkey.zero ∧
  readPubkey s (fresh + 40) ≠ Pubkey.zero ∧
  readPubkey s (fresh + 80) ≠ Pubkey.zero ∧
  readPubkey s fresh ≠ readPubkey s (fresh + 40) ∧
  (s.readU64 (fresh + 32) = 2 ∨ s.readU64 (fresh + 32) = 3) ∧
  (s.readU64 (fresh + 72) = 2 ∨ s.readU64 (fresh + 72) = 3) ∧
  ∀ j : UInt64, j < 9 → Apart s fresh (row data j)

def Evidence (s : SvmState) (data sample : Ptr) : Prop :=
  readPubkey s sample ≠ Pubkey.zero ∧
  readPubkey s (sample + 64) ≠ Pubkey.zero ∧
  ∀ j : UInt64, j < 9 → Unused s sample (row data j)

theorem credentialsIff :
    credentials data fresh s = .ok u t ↔ Credentials s data fresh ∧ t = s := by
  simp only [credentials, Credentials, bind_ok_iff, digestIff, keyNe, apartIff,
    loadU64_ok_iff, require_ok_iff, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq,
    nine, and_assoc, exists_and_left, exists_eq_left, existsUnit]

theorem evidenceIff :
    evidence data sample s = .ok u t ↔ Evidence s data sample ∧ t = s := by
  simp only [evidence, Evidence, bind_ok_iff, digestIff, unusedIff,
    nine, and_assoc, exists_and_left, exists_eq_left, existsUnit]

theorem credentialsNonzero (ok : credentials data fresh s = .ok u t) :
    readPubkey s fresh ≠ Pubkey.zero ∧
    readPubkey s (fresh + 40) ≠ Pubkey.zero ∧
    readPubkey s (fresh + 80) ≠ Pubkey.zero ∧
    readPubkey s fresh ≠ readPubkey s (fresh + 40) := by
  obtain ⟨⟨a,b,h,ne,_⟩,_⟩ := credentialsIff.mp ok
  exact ⟨a,b,h,ne⟩

theorem evidenceNonzero (ok : evidence data sample s = .ok u t) :
    readPubkey s sample ≠ Pubkey.zero ∧ readPubkey s (sample + 64) ≠ Pubkey.zero := by
  obtain ⟨⟨a,b,_⟩,_⟩ := evidenceIff.mp ok
  exact ⟨a,b⟩

theorem noReuse (ok : credentials data fresh s = .ok u t) (hi : i < 9) :
    Apart s fresh (row data i) := by
  obtain ⟨⟨_,_,_,_,_,_,all⟩,_⟩ := credentialsIff.mp ok
  exact all i hi

theorem noHeadReuse (ok : evidence data sample s = .ok u t) (hi : i < 9) :
    readPubkey s (sample + 64) ≠ readPubkey s (row data i + 208) :=
  ((evidenceIff.mp ok).1.2.2 i hi).2

theorem noSampleReuse (ok : evidence data sample s = .ok u t) (hi : i < 9) :
    readPubkey s sample ≠ readPubkey s (row data i + 176) :=
  ((evidenceIff.mp ok).1.2.2 i hi).1

/-! The failure path cannot mutate the journal either. This follows by
    composition of reads and guards, independently of transaction rollback. -/
private def Intact {α : Type} (m : SolanaM α) : Prop :=
  ∀ x, (∃ a, m x = .ok a x) ∨ ∃ code, m x = .err code x

private theorem bindIntact {α β : Type} {m : SolanaM α} {f : α → SolanaM β}
    (first : Intact m) (next : ∀ v, Intact (f v)) : Intact (m >>= f) := by
  intro x
  rcases first x with ⟨v,h⟩ | ⟨code,h⟩
  · simp only [bind, SolanaM.bind, h]
    exact next v x
  · right
    exact ⟨code, by simp only [bind, SolanaM.bind, h]⟩

private theorem guardIntact (b : Bool) (code : UInt64) : Intact (SolanaM.require b code) := by
  intro x
  cases b
  · exact .inr ⟨code,rfl⟩
  · exact .inl ⟨(),rfl⟩

private theorem readIntact (p : Ptr) : Intact (rawLoadU64 p) :=
  fun _ => .inl ⟨_,rfl⟩

private theorem keyIntact (p q : Ptr) : Intact (pubkeyEq p q) :=
  fun _ => .inl ⟨_,(pubkeyEq_ok_iff ..).mpr ⟨rfl,rfl⟩⟩

private theorem neIntact (p q : Ptr) (code : UInt64) : Intact (requireKeyNe p q code) :=
  bindIntact (keyIntact p q) (fun v => guardIntact (!v) code)

private theorem digestIntact (p : Ptr) : Intact (ForecastMarket.requireDigest p) := by
  unfold ForecastMarket.requireDigest loadU64
  repeat' with_reducible first | exact readIntact _ | exact guardIntact _ _ | (apply bindIntact; case' next => intro)

private theorem apartIntact (p q : Ptr) : Intact (apart p q) := by
  unfold apart
  repeat' with_reducible first | exact neIntact _ _ _ | (apply bindIntact; case' next => intro)

private theorem unusedIntact (p q : Ptr) : Intact (unused p q) := by
  unfold unused
  repeat' with_reducible first | exact neIntact _ _ _ | (apply bindIntact; case' next => intro)

private theorem credentialsIntact (p q : Ptr) : Intact (credentials p q) := by
  unfold credentials loadU64
  repeat' with_reducible first
    | exact digestIntact _
    | exact neIntact _ _ _
    | exact readIntact _
    | exact guardIntact _ _
    | exact apartIntact _ _
    | (apply bindIntact; case' next => intro)

private theorem evidenceIntact (p q : Ptr) : Intact (evidence p q) := by
  unfold evidence
  repeat' with_reducible first
    | exact digestIntact _
    | exact unusedIntact _ _
    | (apply bindIntact; case' next => intro)

private theorem eqIntact (p q : Ptr) (code : UInt64) : Intact (requireKeyEq p q code) :=
  bindIntact (keyIntact p q) (fun v => guardIntact v code)

private theorem dupIntact (p : Ptr) (code : UInt64) : Intact (AccountView.requireNonDup p code) := by
  intro x
  simp only [AccountView.requireNonDup, bind, SolanaM.bind, rawLoadU8]
  exact guardIntact _ _ x

private theorem linkedIntact (p q r : Ptr) : Intact (linked p q r) := by
  unfold linked ForecastMarket.requireOwnedAccount AccountView.dataLen loadU64
  repeat' with_reducible first
    | exact dupIntact _ _
    | exact eqIntact _ _ _
    | exact readIntact _
    | exact guardIntact _ _
    | (apply bindIntact; case' next => intro)

private theorem readyIntact (p q r : Ptr) : Intact (ready p q r) := by
  unfold ready AccountView.readDataU64
  repeat' with_reducible first
    | exact linkedIntact _ _ _
    | exact readIntact _
    | exact guardIntact _ _
    | (apply bindIntact; case' next => intro)

private theorem failedIff {m : SolanaM Unit} {p : Prop} (intact : Intact m)
    (ok : m s = .ok () s ↔ p ∧ s = s) :
    (∃ code, m s = .err code t) ↔ ¬p ∧ t = s := by
  rcases intact s with ⟨⟨⟩,h⟩ | ⟨code,h⟩
  · simp [h,(ok.mp h).1]
  · have bad : ¬p := by
      intro hp
      rw [ok.mpr ⟨hp,rfl⟩] at h
      contradiction
    simp [h,bad,eq_comm]

theorem linkedFailure :
    (∃ code, linked event journal program s = .err code t) ↔ ¬Linked s event journal program ∧ t = s :=
  failedIff (linkedIntact _ _ _) linkedIff

theorem readyFailure :
    (∃ code, ready event journal program s = .err code t) ↔ ¬Ready s event journal program ∧ t = s :=
  failedIff (readyIntact _ _ _) readyIff

theorem credentialsFailure :
    (∃ code, credentials data fresh s = .err code t) ↔ ¬Credentials s data fresh ∧ t = s :=
  failedIff (credentialsIntact _ _) credentialsIff

theorem evidenceFailure :
    (∃ code, evidence data sample s = .err code t) ↔ ¬Evidence s data sample ∧ t = s :=
  failedIff (evidenceIntact _ _) evidenceIff

/-- Even if either x is compressed with the opposite point tag, reusing
    a prior observer credential as a capture key (or vice versa) fails. -/
theorem rejectCrossRole (hi : i < 9)
    (reused : readPubkey s fresh = readPubkey s (row data i + 40) ∨
      readPubkey s (fresh + 40) = readPubkey s (row data i)) :
    ∃ code, credentials data fresh s = .err code s := by
  refine credentialsFailure.mpr ⟨?_,rfl⟩
  rintro ⟨_,_,_,_,_,_,all⟩
  obtain ⟨_,a,b,_⟩ := all i hi
  exact reused.elim a b

theorem rejectEnrollmentHead (hi : i < 9)
    (same : readPubkey s (fresh + 80) = readPubkey s (row data i + 80)) :
    ∃ code, credentials data fresh s = .err code s := by
  refine credentialsFailure.mpr ⟨?_,rfl⟩
  rintro ⟨_,_,_,_,_,_,all⟩
  exact (all i hi).2.2.2.2 same

theorem rejectDuplicateHead (hi : i < 9)
    (same : readPubkey s (sample + 64) = readPubkey s (row data i + 208)) :
    ∃ code, evidence data sample s = .err code s := by
  refine evidenceFailure.mpr ⟨?_,rfl⟩
  exact fun valid => (valid.2.2 i hi).2 same

/-- This rejection is independent of the new receipt head. In particular
    changing the head, envelope or signer cannot rescue the same sample. -/
theorem rejectDuplicateSample (hi : i < 9)
    (same : readPubkey s sample = readPubkey s (row data i + 176)) :
    ∃ code, evidence data sample s = .err code s := by
  refine evidenceFailure.mpr ⟨?_,rfl⟩
  exact fun valid => (valid.2.2 i hi).1 same

end Foundra.AuraProvenanceJournal.Proof
