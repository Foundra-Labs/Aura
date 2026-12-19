import Foundra.AuraFiveReserve
import Foundra.AuraEnforceGuard

/-! A fixed-width implementation of the three-reserve classifier for the
    synthetic devnet lab. It takes no truth input and performs no transfers.
    Zero is absence in the view and Pending in the result. -/
set_option warningAsError true
namespace Foundra.AuraLabReserve
open AuraEnforce (triad mismatch)
open AuraFive.Reserve (wrong reports fits resolve)

@[noinline] def possible (a b c d e f g h i j k l w : UInt64) : Bool :=
  let x := triad a b c w
  let y := triad d e f w
  let z := triad g h i w
  let r := triad j k l w
  if x + y + z + r <= 5 then true else if r == 0 then (x == 0 || y == 0 || z == 0) else false

@[noinline] def single (yes no tie : Bool) : UInt64 :=
  if yes then (if no then 0 else if tie then 0 else 2)
  else if no then (if tie then 0 else 3)
  else if tie then 6 else 0

private theorem singleExact (yes no tie : Bool) :
    single yes no tie =
      (if yes && !no && !tie then 2
       else if no && !yes && !tie then 3
       else if tie && !yes && !no then 6
       else 0) := by
  cases yes <;> cases no <;> cases tie <;> rfl

@[noinline] def decideRows (a b c d e f g h i j k l : UInt64) : UInt64 :=
  let yes := possible a b c d e f g h i j k l 2
  let no := possible a b c d e f g h i j k l 3
  let tie := possible a b c d e f g h i j k l 6
  single yes no tie

private theorem branch (p : Prop) [Decidable p] (u v : Bool) :
    (if p then true else if u then v else false) = (decide p || (u && v)) := by
  by_cases h : p <;> cases u <;> simp [h]

private theorem one (a w : UInt64) :
    mismatch a w = UInt64.ofNat (wrong [a] w) := by
  by_cases hz : a = 0
  · simp [hz,mismatch,wrong]
  by_cases he : a = w
  · simp [mismatch,wrong,he]
  simp [mismatch,wrong,hz,he]

private theorem three (a b c w : UInt64) :
    triad a b c w = UInt64.ofNat (wrong [a,b,c] w) := by
  rw [triad,one,one,one,←UInt64.ofNat_add,←UInt64.ofNat_add]
  change _ = UInt64.ofNat (wrong ([a] ++ [b] ++ [c]) w)
  simp only [wrong,List.countP_append]

private theorem countSmall (a b c w : UInt64) : wrong [a,b,c] w ≤ 3 :=
  List.countP_le_length

private theorem countZero (a b c w : UInt64) :
    triad a b c w = 0 ↔ wrong [a,b,c] w = 0 := by
  have := countSmall a b c w
  rw [three,←UInt64.toNat_inj,UInt64.toNat_ofNat',Nat.mod_eq_of_lt (by omega),UInt64.toNat_zero]

theorem possibleExact (a b c d e f g h i j k l w : UInt64) :
    possible a b c d e f g h i j k l w =
      fits ⟨[a,b,c],[d,e,f],[g,h,i],[j,k,l]⟩ w := by
  have ha := countSmall a b c w
  have hb := countSmall d e f w
  have hc := countSmall g h i w
  have hr := countSmall j k l w
  apply Bool.eq_iff_iff.mpr
  simp only [possible,branch]
  simp only [Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,countZero,
    fits,reports,decide_eq_true_eq]
  rw [three,three,three,three,← UInt64.ofNat_add,← UInt64.ofNat_add,← UInt64.ofNat_add,
      UInt64.le_iff_toNat_le,UInt64.toNat_ofNat',Nat.mod_eq_of_lt (by omega),
      show (5 : UInt64).toNat = 5 from rfl]
  simp only [wrong,List.countP_append,or_assoc,decide_eq_true_eq]

/-- Equivalent for every tuple of twelve 64-bit words. No assumption on
    which of the reports are wrong is needed for implementation equality. -/
theorem decideRowsExact (a b c d e f g h i j k l : UInt64) :
    decideRows a b c d e f g h i j k l =
      resolve ⟨[a,b,c],[d,e,f],[g,h,i],[j,k,l]⟩ := by
  simp only [decideRows,singleExact,possibleExact,resolve]

end Foundra.AuraLabReserve
