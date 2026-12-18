import Boundary
import Lean.Data.Json

/-! Local replay harness. The Node verifier checks the pinned contract commitment,
official public key and exact signed bytes before delivering normalized JSON.
Invoking this CLI directly only demonstrates the deterministic decision rule. -/

open Lean Foundra.AuraSportsOracle

open Foundra.AuraIndependentMarket.OracleRule
namespace RuleCLI

private def requireSize (j : Json) (expected : Nat) : Except String Unit := do
  let obj ← j.getObj?
  unless obj.size = expected do throw "Wrong fields in sports oracle input."

private def fixture (j : Json) : Except String Fixture := do
  return {
    sourceId := ← j.getObjValAs? String "sourceId"
    keyId := ← j.getObjValAs? String "keyId"
    eventId := ← j.getObjValAs? String "eventId"
    edition := ← j.getObjValAs? String "edition"
    revision := ← j.getObjValAs? Nat "revision"
    participants := ← j.getObjValAs? (List String) "participants" }

private def terms (j : Json) : Except String Terms := do
  requireSize j 10
  return {
    ruleVersion := ← j.getObjValAs? String "ruleVersion"
    fixture := ← fixture j
    selection := ← j.getObjValAs? String "selection"
    notBefore := ← j.getObjValAs? Nat "notBefore"
    notAfter := ← j.getObjValAs? Nat "notAfter" }

private def status : String → Status
  | "scheduled" => .scheduled
  | "inProgress" => .inProgress
  | "postponed" => .postponed
  | "contested" => .contested
  | "cancelled" => .cancelled
  | "abandoned" => .abandoned
  | "draw" => .draw
  | "final" => .finalResult
  | _ => .unknown

private def observation (j : Json) : Except String Observation := do
  requireSize j 9
  return {
    fixture := ← fixture j
    publishedAt := ← j.getObjValAs? Nat "publishedAt"
    status := status (← j.getObjValAs? String "status")
    winner := ← j.getObjValAs? String "winner" }

private def word (j : Json) : Except String UInt64 := do
  let some n := (← j.getStr?).toNat? | throw "Invalid digest word"
  unless n < 2^64 do throw "Digest word overflow"
  return n.toUInt64

private def evidence (j : Json) : Except String (Evidence Observation) := do
  requireSize j 2
  let #[a,b,c,d] := (← (← j.getObjVal? "digest").getArr?) | throw "Invalid digest"
  return ⟨⟨← word a, ← word b, ← word c, ← word d⟩,← observation (← j.getObjVal? "observation")⟩

def run (str : String) : Except String Json := do
  let rows ← (← Json.parse str).getArr?
  let codes ← rows.mapM fun j => do
    requireSize j 3
    let t ← terms (← j.getObjVal? "terms")
    let obs ← (← (← j.getObjVal? "observations").getArr?).mapM evidence
    let inputs ← j.getObjValAs? (Array (Array Nat)) "markets"
    let results ← inputs.mapM fun data => do
      unless data.size == 952 && data.all (· < 256) do throw "Invalid market data"
      let state : LeanSVM.SvmState := { LeanSVM.SvmState.empty with mem := fun p =>
        (data[(p - Foundra.AuraIndependentMarket.Seal.data).toNat]?.getD 0).toUInt8 }
      return #[ (checked state (Sports.rule t) obs.toList).toNat,
         referenceCredit state (Sports.rule t) obs.toList 0,
         referenceCredit state (Sports.rule t) obs.toList 1 ]
    return toJson ((decideResult (Sports.rule t) obs.toList).toNat, results)
  return toJson codes

end RuleCLI

def main : IO UInt32 := do
  match RuleCLI.run (← (← IO.getStdin).readToEnd) with
  | .ok codes => IO.println codes.compress; return 0
  | .error msg => (← IO.getStderr).putStrLn msg; return 1
