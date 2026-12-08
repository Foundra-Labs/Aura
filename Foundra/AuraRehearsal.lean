import Init.Omega

namespace Foundra.AuraRehearsal

structure Offer where
  price : Nat
  available : Nat
  deriving Repr

def capacity : List Offer → Nat
  | [] => 0
  | head :: tail => head.available + capacity tail

/-- Sweep the offered levels in order, returning unmet shares and total cost. -/
def sweep : List Offer → Nat → Nat × Nat
  | [], quantity => (quantity, 0)
  | head :: tail, quantity =>
    let taken := min quantity head.available
    let (unfilled, cost) := sweep tail (quantity - taken)
    (unfilled, taken * head.price + cost)

def quote (book : List Offer) (quantity : Nat) : Option Nat :=
  let result := sweep book quantity
  if quantity > 0 ∧ result.1 = 0 then some result.2 else none

theorem sweepUnfilled (book : List Offer) (quantity : Nat) :
    (sweep book quantity).1 = quantity - capacity book := by
  induction book generalizing quantity with
  | nil => simp [sweep, capacity]
  | cons offer rest ih =>
    simp only [sweep, capacity, ih]
    omega

theorem quoteFillsExactly (book : List Offer) (quantity : Nat) :
    (quote book quantity).isSome = true ↔ 0 < quantity ∧ quantity ≤ capacity book := by
  by_cases fill : 0 < quantity ∧ quantity ≤ capacity book <;>
    simp [quote, sweepUnfilled, Nat.sub_eq_zero_iff_le, fill]

theorem sweepCostBound (book : List Offer) (quantity face : Nat)
    (priced : ∀ offer ∈ book, offer.price ≤ face) :
    (sweep book quantity).2 ≤ (quantity - (sweep book quantity).1) * face := by
  induction book generalizing quantity with
  | nil => simp [sweep]
  | cons offer rest ih =>
    let taken := min quantity offer.available
    let next := quantity - taken
    have fits : taken ≤ quantity := Nat.min_le_left _ _
    have unfilledFits : (sweep rest next).1 ≤ next := by
      rw [sweepUnfilled]
      exact Nat.sub_le _ _
    have headBound := Nat.mul_le_mul_left taken (priced offer (List.mem_cons_self ..))
    have tailBound := ih next (fun item member => priced item (List.mem_cons_of_mem _ member))
    change taken * offer.price + (sweep rest next).2 ≤ (quantity - (sweep rest next).1) * face
    calc
      _ ≤ taken * face + (next - (sweep rest next).1) * face := Nat.add_le_add headBound tailBound
      _ = (taken + (next - (sweep rest next).1)) * face := (Nat.add_mul ..).symm
      _ = (quantity - (sweep rest next).1) * face := by
        congr 1
        dsimp [next] at *
        omega

theorem filledQuoteCostBound {book : List Offer} {quantity cost face : Nat}
    (priced : ∀ offer ∈ book, offer.price ≤ face) (filled : quote book quantity = some cost) :
    cost ≤ quantity * face := by
  by_cases full : 0 < quantity ∧ (sweep book quantity).1 = 0
  · have total : (sweep book quantity).2 = cost := by simpa [quote, full] using filled
    simpa [total, full.2] using sweepCostBound book quantity face priced
  · simp [quote, full] at filled

def debit (balance cost : Nat) : Option Nat := if cost ≤ balance then some (balance - cost) else none

theorem debitConservesBalance {balance cost remaining : Nat} (filled : debit balance cost = some remaining) :
    remaining + cost = balance := by
  unfold debit at filled
  split at filled <;> simp_all <;> omega

/-- In the paper terminal `none` represents the absence of a quorum. -/
def credit (yesSide : Bool) (quantity cost face : Nat) (verdict : Option Bool) : Nat :=
  match verdict with
  | none => cost
  | some winner => if winner = yesSide then quantity * face else 0

theorem noQuorumRefundsExactCost (side : Bool) (quantity cost face : Nat) :
    credit side quantity cost face none = cost := rfl

theorem winningSharesPayFaceValue (side : Bool) (quantity cost face : Nat) :
    credit side quantity cost face (some side) = quantity * face := by simp [credit]

theorem losingSharesPayZero {side winner : Bool} (quantity cost face : Nat) (lost : winner ≠ side) :
    credit side quantity cost face (some winner) = 0 := by simp [credit, lost]

end Foundra.AuraRehearsal
