import Lean

namespace Foundra.AuraMoneyline

def maxLamports : Nat := 2^64 - 1

def roundedYes (pot yesBps : Nat) : Nat :=
  (pot * yesBps + 5000) / 10000

def split (pot yesBps : Nat) : Option (Nat × Nat) :=
  if 2 ≤ pot ∧ pot ≤ maxLamports ∧ 0 < yesBps ∧ yesBps < 10000 then
    let yes := roundedYes pot yesBps
    if 0 < yes ∧ yes < pot then some (yes, pot - yes) else none
  else none

def atPublishedOdds (yes no yesBps : Nat) : Bool :=
  decide (split (yes + no) yesBps = some (yes, no))

/-- Scaled distance from the requested stake is at most half a lamport. The strict lower
    bound on the requested stake relative to the rounded stake gives half ties to Yes. -/
theorem roundedYesBounds (pot yesBps : Nat) :
    roundedYes pot yesBps * 10000 ≤ pot * yesBps + 5000 ∧
    pot * yesBps < roundedYes pot yesBps * 10000 + 5000 := by
  have divides := Nat.div_add_mod (pot * yesBps + 5000) 10000
  have remainder := Nat.mod_lt (pot * yesBps + 5000) (by decide : 0 < 10000)
  unfold roundedYes
  omega

/-- A published split exists exactly for a valid quote and its unique rounded stake pair. -/
theorem splitExactly (pot yesBps yes no : Nat) :
    split pot yesBps = some (yes, no) ↔
    2 ≤ pot ∧ pot ≤ maxLamports ∧ 0 < yesBps ∧ yesBps < 10000 ∧
    0 < yes ∧ 0 < no ∧ yes + no = pot ∧
    yes * 10000 ≤ pot * yesBps + 5000 ∧ pot * yesBps < yes * 10000 + 5000 := by
  constructor
  · intro quoted
    unfold split at quoted
    split at quoted
    next valid =>
      dsimp only at quoted
      split at quoted
      next positive =>
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj quoted)
        have bounds := roundedYesBounds pot yesBps
        omega
      next => contradiction
    next => contradiction
  · intro conditions
    obtain ⟨hMin, hMax, hBpsMin, hBpsMax, hYes, hNo, hPot, hLow, hHigh⟩ := conditions
    have valid : 2 ≤ pot ∧ pot ≤ maxLamports ∧ 0 < yesBps ∧ yesBps < 10000 :=
      ⟨hMin, hMax, hBpsMin, hBpsMax⟩
    have bounds := roundedYesBounds pot yesBps
    have exact : roundedYes pot yesBps = yes := by omega
    have positive : 0 < yes ∧ yes < pot := by omega
    have complement : pot - yes = no := by omega
    simp [split, valid, exact, positive, complement]

/-- Pricing can be marked published only when both signed stakes match the rounded quote. -/
theorem atPublishedOddsExactly (yes no yesBps : Nat) :
    atPublishedOdds yes no yesBps = true ↔
    2 ≤ yes + no ∧ yes + no ≤ maxLamports ∧ 0 < yesBps ∧ yesBps < 10000 ∧
    0 < yes ∧ 0 < no ∧ yes * 10000 ≤ (yes + no) * yesBps + 5000 ∧
    (yes + no) * yesBps < yes * 10000 + 5000 := by
  simpa [atPublishedOdds] using (splitExactly (yes + no) yesBps yes no)

end Foundra.AuraMoneyline
