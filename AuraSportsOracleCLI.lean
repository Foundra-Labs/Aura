import Foundra.AuraSportsOracle
import Lean.Data.Json

/-! Local replay harness. The Node verifier checks the pinned contract commitment,
official public key and exact signed bytes before delivering normalized JSON.
Invoking this CLI directly only demonstrates the deterministic decision rule. -/

open Lean Foundra.AuraSportsOracle

namespace AuraSportsOracleCLI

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

private def verdictText : Verdict → String
  | .yes => "yes"
  | .no => "no"
  | .voided => "void"
  | .pending => "pending"
  | .unresolved => "unresolved"

def run (s : String) : Except String String := do
  let j ← Json.parse s
  requireSize j 2
  let t ← terms (← j.getObjVal? "terms")
  let obs ← j.getObjVal? "observation"
  let o ← if obs == Json.null then pure none else some <$> observation obs
  return verdictText (evaluate t o)

end AuraSportsOracleCLI

def main : IO UInt32 := do
  let input ← (← IO.getStdin).readToEnd
  match AuraSportsOracleCLI.run input with
  | .ok value => IO.println value; return 0
  | .error msg => (← IO.getStderr).putStrLn msg; return 1

