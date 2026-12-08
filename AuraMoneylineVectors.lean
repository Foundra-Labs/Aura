import Foundra.AuraMoneyline

open Foundra.AuraMoneyline

def main : IO Unit := do
  let pots := [0, 1, 2, 3, 17, 2000000, 2^53 + 1, maxLamports - 1, maxLamports, maxLamports + 1]
  for pot in pots do
    for yesBps in [0:10001] do
      match split pot yesBps with
      | none => IO.println s!"{pot} {yesBps} rejected"
      | some (yes, no) => IO.println s!"{pot} {yesBps} {yes} {no}"
