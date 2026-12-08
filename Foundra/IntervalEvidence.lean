import LeanSVM
import Foundra.ForecastMarket
import Foundra.ReceiptAnchor

set_option warningAsError true

open LeanSVM

namespace Foundra.IntervalEvidence

abbrev inconclusive : UInt64 := 0
abbrev yes : UInt64 := 1
abbrev no : UInt64 := 2

@[inline] def median3 (a b c : UInt64) : UInt64 :=
  if a ≤ b then
    if b ≤ c then b else if a ≤ c then c else a
  else
    if a ≤ c then a else if b ≤ c then c else b

def AtLeastTwo (a b c : Prop) : Prop := (a ∧ b) ∨ (a ∧ c) ∨ (b ∧ c)

theorem medianAbove {a b c bound : UInt64} (agreement : AtLeastTwo (bound ≤ a) (bound ≤ b) (bound ≤ c)) :
    bound ≤ median3 a b c := by
  rcases agreement with ⟨ha, hb⟩ | ⟨ha, hc⟩ | ⟨hb, hc⟩ <;>
    by_cases ab : a ≤ b <;> by_cases bc : b ≤ c <;> by_cases ac : a ≤ c <;>
    simp [median3, ab, bc, ac] <;> simp only [UInt64.le_iff_toNat_le] at * <;> omega

theorem medianBelow {a b c bound : UInt64} (agreement : AtLeastTwo (a ≤ bound) (b ≤ bound) (c ≤ bound)) :
    median3 a b c ≤ bound := by
  rcases agreement with ⟨ha, hb⟩ | ⟨ha, hc⟩ | ⟨hb, hc⟩ <;>
    by_cases ab : a ≤ b <;> by_cases bc : b ≤ c <;> by_cases ac : a ≤ c <;>
    simp [median3, ab, bc, ac] <;> simp only [UInt64.le_iff_toNat_le] at * <;> omega

def Contains (lower upper value : UInt64) : Prop := lower ≤ value ∧ value ≤ upper

/-- One bad interval cannot push the observation outside the fused interval if the other two contain it. -/
theorem fusedContains {al au bl bu cl cu value : UInt64}
    (agreement : AtLeastTwo (Contains al au value) (Contains bl bu value) (Contains cl cu value)) :
    Contains (median3 al bl cl) (median3 au bu cu) value := by
  rcases agreement with ⟨ha, hb⟩ | ⟨ha, hc⟩ | ⟨hb, hc⟩
  · exact ⟨medianBelow (Or.inl ⟨ha.1, hb.1⟩), medianAbove (Or.inl ⟨ha.2, hb.2⟩)⟩
  · exact ⟨medianBelow (Or.inr (Or.inl ⟨ha.1, hc.1⟩)), medianAbove (Or.inr (Or.inl ⟨ha.2, hc.2⟩))⟩
  · exact ⟨medianBelow (Or.inr (Or.inr ⟨hb.1, hc.1⟩)), medianAbove (Or.inr (Or.inr ⟨hb.2, hc.2⟩))⟩

/-- The question is whether the measured value strictly exceeded the strike. -/
@[inline] def decideStrike (lower upper strike : UInt64) : UInt64 :=
  if strike < lower then yes else if upper ≤ strike then no else inconclusive

theorem yesSound {lower upper strike value : UInt64} (inside : Contains lower upper value)
    (decision : decideStrike lower upper strike = yes) : strike < value := by
  unfold decideStrike at decision
  rcases inside with ⟨low, high⟩
  split at decision
  · simp only [UInt64.le_iff_toNat_le, UInt64.lt_iff_toNat_lt] at *
    omega
  · split at decision <;> contradiction

theorem noSound {lower upper strike value : UInt64} (inside : Contains lower upper value)
    (decision : decideStrike lower upper strike = no) : value ≤ strike := by
  unfold decideStrike at decision
  rcases inside with ⟨low, high⟩
  split at decision
  · contradiction
  · split at decision
    · simp only [UInt64.le_iff_toNat_le] at *
      omega
    · contradiction

theorem twoAccurateSourcesRuleOutFalseWinner {al au bl bu cl cu value strike : UInt64}
    (agreement : AtLeastTwo (Contains al au value) (Contains bl bu value) (Contains cl cu value)) :
    let result := decideStrike (median3 al bl cl) (median3 au bu cu) strike
    (result = yes → strike < value) ∧ (result = no → value ≤ strike) :=
  ⟨yesSound (fusedContains agreement), noSound (fusedContains agreement)⟩

theorem straddledStrikeIsInconclusive {lower upper strike : UInt64}
    (lowerBound : lower ≤ strike) (upperBound : strike < upper) :
    decideStrike lower upper strike = inconclusive := by
  have notYes : ¬ strike < lower := by
    simp only [UInt64.le_iff_toNat_le, UInt64.lt_iff_toNat_lt] at *
    omega
  have notNo : ¬ upper ≤ strike := by
    simp only [UInt64.le_iff_toNat_le, UInt64.lt_iff_toNat_lt] at *
    omega
  simp [decideStrike, notYes, notNo]

theorem yesAtHigherStrike {lower upper small large : UInt64} (ordered : small ≤ large)
    (decision : decideStrike lower upper large = yes) : decideStrike lower upper small = yes := by
  unfold decideStrike at decision ⊢
  split at decision
  · have above : small < lower := by
      simp only [UInt64.le_iff_toNat_le, UInt64.lt_iff_toNat_lt] at *
      omega
    simp [above]
  · split at decision <;> contradiction

theorem noAtLowerStrike {lower upper small large : UInt64} (ordered : small ≤ large)
    (decision : decideStrike lower upper small = no) : decideStrike lower upper large = no := by
  unfold decideStrike at decision ⊢
  split at decision
  · contradiction
  · split at decision
    · have notYes : ¬ large < lower := by
        simp only [UInt64.le_iff_toNat_le, UInt64.lt_iff_toNat_lt] at *
        omega
      have below : upper ≤ large := by
        simp only [UInt64.le_iff_toNat_le] at *
        omega
      simp [notYes, below]
    · contradiction

@[inline] def quote (al au bl bu cl cu strike : UInt64) : SolanaM (UInt64 × UInt64 × UInt64) := do
  SolanaM.require (al <= au && bl <= bu && cl <= cu) Err.invalidArgument
  let lower := median3 al bl cl
  let upper := median3 au bu cu
  SolanaM.require (lower <= upper) Err.invalidArgument
  return (lower, upper, decideStrike lower upper strike)

@[inline] def returnQuote (lower upper decision : UInt64) : SolanaM Unit := do
  let result ← stackAlloc 24
  storeU64 result 0 lower
  storeU64 result 8 upper
  storeU64 result 16 decision
  setReturnData result 24

-- This quote instruction evaluates numeric inputs. A market verifier must authenticate the source receipts separately.
def quoteEntrypoint (input : Ptr) : SolanaM Unit := do
  let count ← Input.numAccounts input
  SolanaM.require (count == 0) Err.invalidArgument
  let (ix, _) ← Input.parse0 input
  SolanaM.require (ix.len == 56) Err.invalidInstructionData
  let al ← loadU64 ix.ptr 0
  let au ← loadU64 ix.ptr 8
  let bl ← loadU64 ix.ptr 16
  let bu ← loadU64 ix.ptr 24
  let cl ← loadU64 ix.ptr 32
  let cu ← loadU64 ix.ptr 40
  let strike ← loadU64 ix.ptr 48
  let (lower, upper, decision) ← quote al au bl bu cl cu strike
  returnQuote lower upper decision

-- Each source signs the domain tag, the observation identifier, and the exact two bounds.
@[noinline] def checkReceiptBounds (receipt : AccountView) (anchor observation source bounds : Ptr) : SolanaM Unit := do
  ForecastMarket.requireOwnedAccount receipt anchor ReceiptAnchor.recordSize
  requireKeyEq (AccountView.keyPtr receipt) (source + 32) Err.invalidAccountData
  let version ← AccountView.readDataU64 receipt 0
  SolanaM.require (version == 1) Err.uninitializedAccount
  let data := AccountView.dataPtr receipt
  requireKeyEq (data + ReceiptAnchor.publisherOffset) source Err.invalidAccountData
  let tag ← stackAlloc 8
  storeU64 tag 0 0x31474e5241525541 -- AURARNG1
  let descriptors ← stackAlloc 48
  storeU64 descriptors 0 tag
  storeU64 descriptors 8 8
  storeU64 descriptors 16 observation
  storeU64 descriptors 24 32
  storeU64 descriptors 32 bounds
  storeU64 descriptors 40 16
  let digest ← stackAlloc 32
  let status ← sha256 descriptors 3 digest
  SolanaM.require (status == 0) Err.invalidArgument
  requireKeyEq (data + ReceiptAnchor.digestOffset) digest Err.invalidAccountData

@[inline] def checkReceipt (receipt : AccountView) (anchor observation source : Ptr) : SolanaM Unit :=
  checkReceiptBounds receipt anchor observation source (source + 64)

-- The consuming market pins the anchor, observation, three signer/address pairs, and strike before wagering.
def receiptQuoteEntrypoint (input : Ptr) : SolanaM Unit := do
  let count ← Input.numAccounts input
  SolanaM.require (count == 3) Err.invalidArgument
  let (first, second, third, ix, _) ← Input.parse3 input
  SolanaM.require (ix.len == 312) Err.invalidInstructionData
  let anchor := ix.ptr
  let observation := ix.ptr + 32
  ForecastMarket.requireDigest observation
  let strike ← loadU64 ix.ptr 64
  let a := ix.ptr + 72
  let b := ix.ptr + 152
  let c := ix.ptr + 232
  requireKeyNe a b Err.invalidInstructionData
  requireKeyNe a c Err.invalidInstructionData
  requireKeyNe b c Err.invalidInstructionData
  checkReceipt first anchor observation a
  checkReceipt second anchor observation b
  checkReceipt third anchor observation c
  let al ← loadU64 a 64
  let au ← loadU64 a 72
  let bl ← loadU64 b 64
  let bu ← loadU64 b 72
  let cl ← loadU64 c 64
  let cu ← loadU64 c 72
  let (lower, upper, decision) ← quote al au bl bu cl cu strike
  returnQuote lower upper decision

end Foundra.IntervalEvidence
