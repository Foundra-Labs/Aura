import Lean
import Foundra.AuraEarthquakeOracle

open Lean Foundra.AuraEarthquakeOracle

deriving instance FromJson for Observation

private structure ReplayRequest where
  observation : Observation
  thresholdHundredths : Nat
  deriving FromJson

private def verdictText : Verdict → String
  | .yes => "yes"
  | .no => "no"
  | .unresolved => "unresolved"

def main : IO UInt32 := do
  let input ← (← IO.getStdin).readToEnd
  let data : Except String ReplayRequest := Json.parse input >>= fromJson?
  match data with
  | .ok request =>
    IO.println (verdictText (evaluate request.observation request.thresholdHundredths))
    return 0
  | .error detail =>
    IO.eprintln s!"Invalid USGS replay input: {detail}"
    return 1
