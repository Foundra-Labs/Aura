import Std

/-!
Reviewed USGS Ridgecrest catalog replay. The archive verifier supplies the
checked representation of the pinned source response. This module only decides
whether that reviewed edition reports a magnitude at or above the threshold.
-/

namespace Foundra.AuraEarthquakeOracle

def sourceUrl : String :=
  "https://earthquake.usgs.gov/fdsnws/event/1/query?format=csv&eventid=ci38457511"

structure Observation where
  source : String
  eventId : String
  originUtc : String
  updatedUtc : String
  network : String
  magnitudeSource : String
  eventType : String
  magnitudeType : String
  reviewStatus : String
  magnitudeHundredths : Nat

def MatchesReviewedArchive (o : Observation) : Prop :=
  o.source = sourceUrl ∧ o.eventId = "ci38457511" ∧
  o.originUtc = "2019-07-06T03:19:53.040Z" ∧ o.updatedUtc = "2026-12-03T15:28:54.745Z" ∧
  o.network = "ci" ∧ o.magnitudeSource = "ci" ∧ o.eventType = "earthquake" ∧
  o.magnitudeType = "mw" ∧ o.reviewStatus = "reviewed"

instance (o : Observation) : Decidable (MatchesReviewedArchive o) := by
  unfold MatchesReviewedArchive
  infer_instance

inductive Verdict where
  | yes | no | unresolved
  deriving DecidableEq, Repr

def evaluate (o : Observation) (thresholdHundredths : Nat) : Verdict :=
  if MatchesReviewedArchive o then
    if thresholdHundredths ≤ o.magnitudeHundredths then .yes else .no
  else .unresolved

theorem yesExactly (o : Observation) (thresholdHundredths : Nat) :
    evaluate o thresholdHundredths = .yes ↔
      MatchesReviewedArchive o ∧ thresholdHundredths ≤ o.magnitudeHundredths := by
  by_cases archive : MatchesReviewedArchive o <;>
    by_cases magnitude : thresholdHundredths ≤ o.magnitudeHundredths <;>
    simp [evaluate, archive, magnitude]

theorem noExactly (o : Observation) (thresholdHundredths : Nat) :
    evaluate o thresholdHundredths = .no ↔
      MatchesReviewedArchive o ∧ o.magnitudeHundredths < thresholdHundredths := by
  by_cases archive : MatchesReviewedArchive o <;>
    by_cases magnitude : thresholdHundredths ≤ o.magnitudeHundredths <;>
    simp [evaluate, archive, magnitude, Nat.lt_of_not_ge]

theorem unresolvedExactly (o : Observation) (thresholdHundredths : Nat) :
    evaluate o thresholdHundredths = .unresolved ↔ ¬ MatchesReviewedArchive o := by
  by_cases archive : MatchesReviewedArchive o <;>
    by_cases magnitude : thresholdHundredths ≤ o.magnitudeHundredths <;>
    simp [evaluate, archive, magnitude]

private def reviewedRidgecrest : Observation :=
  { source := sourceUrl
    eventId := "ci38457511"
    originUtc := "2019-07-06T03:19:53.040Z"
    updatedUtc := "2026-12-03T15:28:54.745Z"
    network := "ci"
    magnitudeSource := "ci"
    eventType := "earthquake"
    magnitudeType := "mw"
    reviewStatus := "reviewed"
    magnitudeHundredths := 710 }

#guard evaluate reviewedRidgecrest 710 = .yes
#guard evaluate reviewedRidgecrest 711 = .no
#guard evaluate { reviewedRidgecrest with eventId := "ci38457512" } 710 = .unresolved
#guard evaluate { reviewedRidgecrest with updatedUtc := "2026-12-04T15:28:54.745Z" } 710 = .unresolved
#guard evaluate { reviewedRidgecrest with reviewStatus := "automatic" } 710 = .unresolved
#guard evaluate { reviewedRidgecrest with source := "https://example.com" } 710 = .unresolved

#print axioms yesExactly
#print axioms noExactly
#print axioms unresolvedExactly

end Foundra.AuraEarthquakeOracle
