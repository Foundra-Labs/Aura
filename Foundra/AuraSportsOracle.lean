import Std

/-!
The official participant-wins rule. This pure module consumes the result of the
trusted signature/contract-commitment verifier. Its argument is not evidence of
authenticity by itself. No function in this module moves funds. A signature
authenticates the issuer's statement; the issuer must also supply truthful,
canonical results for the agreed edition and revision.
-/

namespace Foundra.AuraSportsOracle

/-- Participant identifiers use the source's agreed stable order. -/
structure Fixture where
  sourceId : String
  keyId : String
  eventId : String
  edition : String
  revision : Nat
  participants : List String
  deriving Repr, DecidableEq

structure Terms where
  ruleVersion : String
  fixture : Fixture
  selection : String
  notBefore : Nat
  notAfter : Nat
  deriving Repr, DecidableEq

inductive Status where
  | scheduled | inProgress | postponed | contested | cancelled | abandoned | draw | finalResult | unknown
  deriving Repr, DecidableEq

structure Observation where
  fixture : Fixture
  publishedAt : Nat
  status : Status
  winner : String
  deriving Repr, DecidableEq

inductive Verdict where
  | yes | no | voided | pending | unresolved
  deriving Repr, DecidableEq

def validTerms (t : Terms) : Bool :=
  let f := t.fixture
  t.ruleVersion == "participant-wins-v1" &&
    [f.sourceId, f.eventId, f.edition].all (fun id => !id.isEmpty) &&
    f.keyId.length == 64 && f.keyId.toList.all (fun c => "0123456789abcdef".contains c) &&
    decide (2 ≤ f.participants.length) && f.participants.all (fun id => !id.isEmpty) &&
    decide f.participants.Nodup && f.participants.contains t.selection &&
    decide (t.notBefore ≤ t.notAfter)

/-- Inclusive publication interval, in epoch seconds. A different revision,
participant order, edition, source, key, or event fails the same check. -/
def agreesWithTerms (t : Terms) (o : Observation) : Bool :=
  decide (t.fixture = o.fixture) && decide (t.notBefore ≤ o.publishedAt) &&
    decide (o.publishedAt ≤ t.notAfter)

private def nonWinningStatus : Status → Verdict
  | .scheduled | .inProgress | .postponed => .pending
  | .draw | .cancelled | .abandoned => .voided
  | .contested | .finalResult | .unknown => .unresolved

private def classify (t : Terms) (o : Observation) : Verdict :=
  if o.status = .finalResult then
    if o.winner ∈ t.fixture.participants then
      if o.winner = t.selection then .yes else .no
    else .unresolved
  else if o.winner = "" then nonWinningStatus o.status else .unresolved

/-- No observed result remains pending. The decision depends only on the
committed terms and one exact, authenticated statement. -/
def evaluate (t : Terms) (observation : Option Observation) : Verdict :=
  if validTerms t then
    match observation with
    | none => .pending
    | some o => if agreesWithTerms t o then classify t o else .unresolved
  else .unresolved

theorem exactFixtureAndWindow (t : Terms) (o : Observation) :
    agreesWithTerms t o = true ↔ t.fixture = o.fixture ∧
      t.notBefore ≤ o.publishedAt ∧ o.publishedAt ≤ t.notAfter := by
  simp only [agreesWithTerms, Bool.and_eq_true, decide_eq_true_eq, and_assoc]

theorem missingRemainsPending (t : Terms) (valid : validTerms t = true) :
    evaluate t none = .pending := by simp [evaluate, valid]

theorem mismatchedEvidenceUnresolved (t : Terms) (o : Observation)
    (wrong : agreesWithTerms t o = false) : evaluate t (some o) = .unresolved := by
  by_cases valid : validTerms t = true <;> simp [evaluate, valid, wrong]

private theorem neutralStatusCannotChoose (s : Status) :
    nonWinningStatus s ≠ .yes ∧ nonWinningStatus s ≠ .no := by
  cases s <;> decide

theorem yesExactly (t : Terms) (o : Observation) :
    evaluate t (some o) = .yes ↔ validTerms t = true ∧ agreesWithTerms t o = true ∧
      o.status = .finalResult ∧ o.winner ∈ t.fixture.participants ∧ o.winner = t.selection := by
  by_cases valid : validTerms t = true
  · by_cases bound : agreesWithTerms t o = true
    · by_cases final : o.status = .finalResult
      · by_cases member : o.winner ∈ t.fixture.participants <;>
          by_cases selected : o.winner = t.selection <;>
          simp_all [evaluate, classify]
      · have neutral := (neutralStatusCannotChoose o.status).1
        by_cases empty : o.winner = "" <;>
          simp [evaluate, classify, valid, bound, final, empty, neutral]
    · simp [evaluate, valid, bound]
  · simp [evaluate, valid]

theorem noExactly (t : Terms) (o : Observation) :
    evaluate t (some o) = .no ↔ validTerms t = true ∧ agreesWithTerms t o = true ∧
      o.status = .finalResult ∧ o.winner ∈ t.fixture.participants ∧ o.winner ≠ t.selection := by
  by_cases valid : validTerms t = true
  · by_cases bound : agreesWithTerms t o = true
    · by_cases final : o.status = .finalResult
      · by_cases member : o.winner ∈ t.fixture.participants <;>
          by_cases selected : o.winner = t.selection <;>
          simp_all [evaluate, classify]
      · have neutral := (neutralStatusCannotChoose o.status).2
        by_cases empty : o.winner = "" <;>
          simp [evaluate, classify, valid, bound, final, empty, neutral]
    · simp [evaluate, valid, bound]
  · simp [evaluate, valid]

namespace Tests

private def sample : Fixture := {
  sourceId := "local-test"
  keyId := "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa"
  eventId := "fixture-17"
  edition := "official-final"
  revision := 1
  participants := ["red", "gold", "blue"] }

private def contract : Terms := {
  ruleVersion := "participant-wins-v1", fixture := sample, selection := "gold"
  notBefore := 100, notAfter := 200 }

private def record : Observation := {
  fixture := sample, publishedAt := 160, status := .finalResult, winner := "gold" }

private def replay (o : Observation) := evaluate contract (some o)

#guard evaluate contract none = .pending
#guard replay record = .yes
#guard replay { record with publishedAt := 100 } = .yes
#guard replay { record with publishedAt := 200, winner := "blue" } = .no
#guard replay { record with publishedAt := 99 } = .unresolved
#guard replay { record with publishedAt := 201 } = .unresolved
#guard replay { record with winner := "outside" } = .unresolved
#guard replay { record with winner := "" } = .unresolved
#guard replay { record with status := .inProgress, winner := "" } = .pending
#guard replay { record with status := .postponed, winner := "" } = .pending
#guard replay { record with status := .scheduled, winner := "" } = .pending
#guard replay { record with status := .draw, winner := "" } = .voided
#guard replay { record with status := .cancelled, winner := "" } = .voided
#guard replay { record with status := .abandoned, winner := "" } = .voided
#guard replay { record with status := .contested, winner := "" } = .unresolved
#guard replay { record with status := .unknown, winner := "" } = .unresolved
#guard replay { record with status := .draw } = .unresolved
#guard replay { record with fixture := { sample with sourceId := "other" } } = .unresolved
#guard replay { record with fixture := { sample with keyId := "other" } } = .unresolved
#guard replay { record with fixture := { sample with edition := "provisional" } } = .unresolved
#guard replay { record with fixture := { sample with revision := 2 } } = .unresolved
#guard replay { record with fixture := { sample with eventId := "fixture-18" } } = .unresolved
#guard replay { record with fixture := { sample with participants := ["gold", "red", "blue"] } } = .unresolved
#guard evaluate { contract with selection := "outside" } (some record) = .unresolved
#guard evaluate { contract with ruleVersion := "other-v1" } (some record) = .unresolved
#guard evaluate { contract with fixture := { sample with participants := ["gold", "gold"] } } none =
    .unresolved

end Tests

end Foundra.AuraSportsOracle

