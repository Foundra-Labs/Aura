import Foundra.AuraRehearsal

open Foundra.AuraRehearsal

def demoBook (price : Nat) : List Offer :=
  [⟨price, 18⟩, ⟨price + 16, 31⟩, ⟨price + 32, 58⟩]

def main : IO Unit := do
  for (market, yesPrice) in [("block-activity", 630), ("block-burst", 470), ("publisher-dispute", 510)] do
    for (side, price) in [("yes", yesPrice), ("no", 1010 - yesPrice)] do
      for quantity in [0:110] do
        let result := (quote (demoBook price) quantity).map toString |>.getD "rejected"
        IO.println s!"quote {market} {side} {quantity} {result}"
    for verdict in [none, some true, some false] do
      for side in [true, false] do
        let cost := 10 * (if side then yesPrice else 1010 - yesPrice)
        let outcome := (verdict.map (fun v => if v then "yes" else "no")).getD "refund"
        let sideName := if side then "yes" else "no"
        IO.println s!"credit {market} {outcome} {sideName} {credit side 10 cost 1000 verdict}"
