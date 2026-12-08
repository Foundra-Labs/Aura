import Foundra.AuraBlockOracle
import Lean.Data.Json
import LeanSVM.Verify.CryptoPda

open Lean

namespace AuraExplorer

def sha256 (bytes : ByteArray) : String :=
  let digits := "0123456789abcdef".toList.toArray
  String.ofList ((LeanSVM.Verify.sha256 bytes.data.toList).flatMap fun byte =>
    [digits[byte.toNat / 16]!, digits[byte.toNat % 16]!])

private def artifactSha256 := "167d9a506281d7295e6964779bcfef333e7cc37efb8c5e3f96bde3ad84de862b"
private def rehearsalProofSha256 := "5e14d3d515ad91734466b418d7fe5dc72c7df46649ff0e12ad4f2255643505b4"
private def programSha256 := "99858c157b8c404acd437d2f296e0aa93e9a2782325162deed5d3a0c524fb996"
private def releaseUrl := "https://github.com/Foundra-Labs/Aura/tree/v0.1.0"
private def releaseFiles := "https://github.com/Foundra-Labs/Aura/blob/v0.1.0"
private def proofUrl := releaseFiles ++ "/pilot/aura-market-example.json"
private def replayUrl := releaseFiles ++ "/verify-aura-market-example.mjs"

private structure EvaluatorDeployment where
  program : String
  programData : String
  authority : String
  signature : String
  slot : Nat
  elfBytes : Nat
  elfSha256 : String
  simulationSlot : Nat
  simulationUnits : Nat

private def evaluatorDeployment : Option EvaluatorDeployment := some {
  program := "HTYag1HWmKWD4u4qDNLq1a7rATF9BRm4r5NhA6vDasSg"
  programData := "Ckhrz6VWxMR6kFwQs6oJ5Pu2mZmsXKzHqRT7tWhQeTRo"
  authority := "6teFzrP8qE9qHPwVbgnETBSJ6KRf7CVMaFagR3GUJVWh"
  signature := "4L5jLbRYgja4hvveURt54sXAUNiFxTW1LTV4jv3HsR52rvnbvPvhd4sGQFPtt3xuUbDquukexKrDNR6PiaYFS9zL"
  slot := 530789441
  elfBytes := 904
  elfSha256 := "1c9f935b4978e4c71faf23e333ead45b03b99eac6cae4523a76973dc568b1208"
  simulationSlot := 530789443
  simulationUnits := 131
}

structure Entry where
  market : String
  program : String
  question : String
  rule : String
  source : String
  feed : String
  observationId : String
  blockhash : String
  cutoff : Nat
  windowEnd : Nat
  block : Nat
  parent : Nat
  count : Nat
  threshold : Nat
  settlementSlot : Nat
  yesPayout : Nat
  noPayout : Nat
  termsSha256 : String
  evidenceSha256 : String
  opening : String
  reports : Array String
  closing : String
  deriving Inhabited

private structure RehearsalTransaction where
  signature : String
  slot : Nat

private structure RehearsalReport where
  publisher : String
  transaction : RehearsalTransaction

private structure Rehearsal where
  market : String
  funding : RehearsalTransaction
  reports : Array RehearsalReport
  closing : RehearsalTransaction
  block : Nat
  count : Nat
  threshold : Nat
  yesStake : Nat
  noStake : Nat
  yesPayout : Nat
  noPayout : Nat
  evidenceSha256 : String

private def require (ok : Bool) (message : String) : Except String Unit :=
  unless ok do throw message

private def uint (text : String) : Except String Nat := do
  let some value := text.toNat? | throw "Expected a decimal integer."
  require (toString value == text && value < 2^64) "Expected a canonical u64 decimal integer."
  return value

private def getUInt (json : Json) (key : String) : Except String Nat := do
  uint (← json.getObjValAs? String key)

private def base58 (text : String) (minLength maxLength : Nat) : Bool :=
  minLength ≤ text.length && text.length ≤ maxLength &&
    text.toList.all fun c => "123456789ABCDEFGHJKLMNPQRSTUVWXYZabcdefghijkmnopqrstuvwxyz".contains c

private def hexHash (text : String) : Bool :=
  text.length == 64 && text.toList.all fun c => "0123456789abcdef".contains c

private def validDeployment (receipt : EvaluatorDeployment) : Bool :=
  [receipt.program, receipt.programData, receipt.authority].all (base58 · 32 44) &&
  receipt.program != receipt.programData && receipt.program != receipt.authority &&
  receipt.programData != receipt.authority && base58 receipt.signature 64 88 &&
  hexHash receipt.elfSha256 && receipt.slot > 0 && receipt.simulationSlot ≥ receipt.slot &&
  receipt.elfBytes > 0 && receipt.simulationUnits > 0

def parseEntry (bytes : ByteArray) : Except String Entry := do
  require (bytes.size ≤ 16_384) "The proof artifact exceeds the size limit."
  require (sha256 bytes == artifactSha256) "This file does not match the published Aura proof artifact."
  let some text := String.fromUTF8? bytes | throw "Invalid UTF-8 proof artifact."
  let record ← Json.parse text
  let termsText ← record.getObjValAs? String "terms"
  let evidenceText ← record.getObjValAs? String "evidence"
  let terms ← Json.parse termsText
  let evidence ← Json.parse evidenceText
  let payout ← record.getObjVal? "payout"
  let network ← evidence.getObjValAs? String "cluster"
  let unit ← evidence.getObjValAs? String "unit"
  let feed ← evidence.getObjValAs? String "feed"
  require (network == "devnet" && unit == "transactions" &&
    feed == "solana-devnet:first-finalized-block-transaction-count:v1") "Unexpected observation source."
  let market ← record.getObjValAs? String "market"
  let program ← record.getObjValAs? String "program"
  let blockhash ← evidence.getObjValAs? String "blockhash"
  let observationId ← evidence.getObjValAs? String "observationId"
  require (base58 market 32 44 && base58 program 32 44 && base58 blockhash 32 44 && hexHash observationId)
    "Invalid market, program, block hash, or observation ID."
  let opening ← record.getObjValAs? String "opening"
  let reports ← record.getObjValAs? (Array String) "reports"
  let closing ← record.getObjValAs? String "closing"
  require (reports.size == 2 && reports[0]! != reports[1]! &&
    (reports.push opening |>.push closing).all (base58 · 64 88)) "Invalid transaction IDs."
  let cutoff ← getUInt terms "cutoff"
  let evidenceCutoff ← getUInt evidence "cutoff"
  let windowEnd ← getUInt evidence "windowEnd"
  let block ← getUInt evidence "blockSlot"
  let parent ← getUInt evidence "parentSlot"
  let settlementSlot ← getUInt record "finalSlot"
  require (cutoff == evidenceCutoff && windowEnd == cutoff + 63 && settlementSlot ≥ windowEnd)
    "Invalid recorded slot order."
  let bounds ← evidence.getObjValAs? (Array String) "bounds"
  require (bounds.size == 2 && bounds[0]! == bounds[1]!) "Expected one exact transaction count."
  let count ← uint bounds[0]!
  let threshold ← terms.getObjValAs? Nat "threshold"
  let yesPayout ← getUInt payout "yesAmount"
  let noPayout ← getUInt payout "noAmount"
  require (0 < threshold && threshold < 2^64) "Expected a positive u64 threshold."
  let verdict := Foundra.AuraBlockOracle.evaluate (UInt64.ofNat cutoff) (UInt64.ofNat windowEnd)
    (UInt64.ofNat block) (UInt64.ofNat parent) (UInt64.ofNat count) (UInt64.ofNat threshold)
  require (verdict == some 1 && yesPayout > 0 && noPayout == 0) "The recorded payout disagrees with the rule."
  let question ← terms.getObjValAs? String "question"
  let rule ← terms.getObjValAs? String "rule"
  let source ← terms.getObjValAs? String "source"
  let termsSha256 := sha256 termsText.toUTF8
  let evidenceSha256 := sha256 evidenceText.toUTF8
  return {
    market := market
    program := program
    feed := feed
    blockhash := blockhash
    observationId := observationId
    cutoff := cutoff
    windowEnd := windowEnd
    block := block
    parent := parent
    count := count
    threshold := threshold
    settlementSlot := settlementSlot
    yesPayout := yesPayout
    noPayout := noPayout
    opening := opening
    reports := reports
    closing := closing
    question := question
    rule := rule
    source := source
    termsSha256 := termsSha256
    evidenceSha256 := evidenceSha256
  }

private def positiveUInt (json : Json) (key : String) : Except String Nat := do
  let value ← json.getObjValAs? Nat key
  require (0 < value && value < 2^64) s!"Expected a positive u64 for {key}."
  return value

private def parseRehearsalTransaction (json : Json) : Except String RehearsalTransaction := do
  let signature ← json.getObjValAs? String "signature"
  require (base58 signature 64 88) "Invalid rehearsal transaction signature."
  return { signature, slot := ← positiveUInt json "slot" }

private def parseRehearsal (bytes : ByteArray) : Except String Rehearsal := do
  require (bytes.size ≤ 16_384) "The rehearsal proof exceeds the size limit."
  require (sha256 bytes == rehearsalProofSha256) "This file does not match the pinned rehearsal proof."
  let some text := String.fromUTF8? bytes | throw "Invalid UTF-8 rehearsal proof."
  let record ← Json.parse text
  let format ← record.getObjValAs? String "format"
  let market ← record.getObjValAs? String "market"
  let program ← record.getObjValAs? String "program"
  let account ← record.getObjVal? "account"
  let owner ← account.getObjValAs? String "owner"
  let accountData ← account.getObjValAs? (Array String) "data"
  let executable ← account.getObjValAs? Bool "executable"
  let terms ← record.getObjValAs? String "terms"
  let evidence ← record.getObjValAs? String "evidence"
  require (format == "foundra-aura/audit/v1" && base58 market 32 44 &&
    program == "8rQqhuYky5d6TmY76t3GqoTPJ92z553ba9pZZvU5aM7d" && owner == program &&
    !executable && accountData.size == 2 && accountData[0]! != "" && accountData[1]! == "base64" &&
    terms != "" && evidence != "") "Unexpected rehearsal audit proof."
  let finalizedSlot ← positiveUInt record "finalizedSlot"
  let rehearsal ← record.getObjVal? "rehearsal"
  let custody ← rehearsal.getObjValAs? String "custody"
  let network ← rehearsal.getObjValAs? String "network"
  let outcome ← rehearsal.getObjValAs? String "outcome"
  let evidenceSha256 ← rehearsal.getObjValAs? String "evidenceSha256"
  require (custody == "foundra-operated" && network == "solana:devnet" && outcome == "yes" &&
    hexHash evidenceSha256) "Unexpected rehearsal custody, network, outcome, or evidence commitment."
  let funding ← parseRehearsalTransaction (← rehearsal.getObjVal? "funding")
  let closing ← parseRehearsalTransaction (← rehearsal.getObjVal? "closing")
  let reports ← (← rehearsal.getObjValAs? (Array Json) "reports").mapM fun report => do
    let publisher ← report.getObjValAs? String "publisher"
    require (base58 publisher 32 44) "Invalid rehearsal publisher address."
    return { publisher, transaction := ← parseRehearsalTransaction report : RehearsalReport }
  let publishers := reports.toList.map (·.publisher)
  let signatures := funding.signature :: closing.signature :: reports.toList.map (·.transaction.signature)
  require (reports.size == 3 && publishers.eraseDups.length == 3 && signatures.eraseDups.length == 5)
    "Expected three distinct publishers and five distinct transaction signatures."
  let source ← rehearsal.getObjVal? "source"
  let block ← positiveUInt source "blockSlot"
  let count ← positiveUInt source "transactionCount"
  let threshold ← positiveUInt source "minimumTransactions"
  require (funding.slot < block && closing.slot ≤ finalizedSlot && count ≥ threshold &&
    reports.all (fun report => block ≤ report.transaction.slot && report.transaction.slot < closing.slot))
    "Invalid rehearsal slots or count."
  let stakes ← rehearsal.getObjVal? "stakeLamports"
  let payouts ← rehearsal.getObjVal? "payoutLamports"
  let yesStake ← getUInt stakes "yes"
  let noStake ← getUInt stakes "no"
  let yesPayout ← getUInt payouts "yes"
  let noPayout ← getUInt payouts "no"
  require (yesStake > 0 && noStake > 0 && yesPayout == yesStake + noStake && noPayout == 0)
    "The rehearsal payout disagrees with the stakes or recorded outcome."
  return {
    market := market
    funding := funding
    reports := reports
    closing := closing
    block := block
    count := count
    threshold := threshold
    yesStake := yesStake
    noStake := noStake
    yesPayout := yesPayout
    noPayout := noPayout
    evidenceSha256 := evidenceSha256
  }

def escape (value : String) : String :=
  String.join (value.toList.map fun c => match c with
    | '&' => "&amp;" | '<' => "&lt;" | '>' => "&gt;" | '"' => "&quot;" | '\'' => "&#39;"
    | other => String.singleton other)

private def comma (number : Nat) : String := Id.run do
  let digits := (toString number).toList.reverse
  let mut output := []
  for (character, index) in digits.zipIdx do
    if index > 0 && index % 3 == 0 then output := ',' :: output
    output := character :: output
  return String.ofList output

private def chainLink (route value name : String) : String :=
  s!"<a href='https://explorer.solana.com/{route}/{escape value}?cluster=devnet'>{escape name}</a>"

private def fact (label value : String) : String :=
  s!"<div><dt>{escape label}</dt><dd>{escape value}</dd></div>"

private def hashFact (label value : String) : String :=
  s!"<div><dt>{escape label}</dt><dd><code>{escape value}</code></dd></div>"

private def deploymentDetails (entry : Entry) : String :=
  match evaluatorDeployment with
  | none => "<p><strong>Devnet evaluator deployment pending</strong></p><p>Lean runs the rule during the site build.</p>"
  | some receipt => s!"<p><strong>Finalized devnet deployment</strong></p>
<p>The deployed program evaluates the block window and transaction-count rule. Its verified binary and transaction are recorded below. The historical wager used Aura’s settlement program.</p>
<dl>{hashFact "Evaluator program" receipt.program}{hashFact "ProgramData account" receipt.programData}
{hashFact "Upgrade authority" receipt.authority}{hashFact "Deployment signature" receipt.signature}
{fact "Finalized deployment slot" (toString receipt.slot)}{fact "Certified ELF size" s!"{receipt.elfBytes} bytes"}
{hashFact "Verified evaluator ELF SHA-256" receipt.elfSha256}</dl>
<p class='links'>{chainLink "address" receipt.program "Evaluator program"}{chainLink "address" receipt.programData "ProgramData account"}{chainLink "address" receipt.authority "Upgrade authority"}{chainLink "tx" receipt.signature "Deployment transaction"}</p>
<p>Unsigned devnet simulation at slot {receipt.simulationSlot} returned Yes and used {receipt.simulationUnits} compute units. It used the archived inputs above, including block {entry.block}, {entry.count} transactions, and threshold {entry.threshold}. Lean also evaluates the recorded rule during this site build.</p>"

private def rehearsalDetails (entry : Rehearsal) : String :=
  let reports := String.join (entry.reports.toList.zipIdx.map fun (report, index) =>
    let number := index + 1
    s!"<li>{chainLink "tx" report.transaction.signature s!"Report {number}"} at slot {report.transaction.slot} ·
{chainLink "address" report.publisher s!"Publisher {number} account"}<code>{escape report.publisher}</code></li>")
  s!"<section class='box' id='publisher-rehearsal' aria-labelledby='publisher-rehearsal-title'>
<h2 id='publisher-rehearsal-title'>Foundra-operated publisher rehearsal</h2>
<p>Three publisher keys operated by Foundra Labs reported Yes with the same evidence for this separate Solana devnet wager. The market required two matching reports.</p>
<div class='grid'><dl>
{fact "Observed source" s!"Block {entry.block} · {entry.count} transactions · minimum {entry.threshold}"}
{fact "Test stakes" s!"{comma entry.yesStake} lamports on Yes · {comma entry.noStake} on No"}
{fact "Finalized payouts" s!"{comma entry.yesPayout} lamports to Yes · {comma entry.noPayout} to No"}
{hashFact "Evidence SHA-256" entry.evidenceSha256}{hashFact "Proof JSON SHA-256" rehearsalProofSha256}</dl>
<ul class='trail'>
<li>{chainLink "tx" entry.funding.signature "Funding"} at slot {entry.funding.slot}</li>{reports}
<li>{chainLink "tx" entry.closing.signature "Settlement"} at slot {entry.closing.slot}</li></ul></div>
<p class='links'>{chainLink "address" entry.market "Market account"}{chainLink "block" (toString entry.block) "Source block"}
<a href='/oracle/rehearsal-proof.json' download>Download rehearsal proof JSON</a></p></section>"

private def css := r#"
:root {
  color-scheme: light;
  font: 16px/1.55 system-ui,sans-serif;
  --ink: #151621;
  --muted: #565a70;
  --line: #dedfeb;
  --paper: #f3f4f8;
  --violet: #5c34cc;
  --periwinkle: #b5c0f6;
}
* {
  box-sizing: border-box;
}
body {
  margin: 0;
  color: var(--ink);
  background: var(--paper);
}
a {
  color: #4e2db6;
  text-underline-offset: .2em;
}
a:hover {
  text-decoration-thickness: 2px;
}
a:focus-visible,summary:focus-visible {
  outline: 2px solid var(--violet);
  outline-offset: 4px;
}
.wrap {
  width: min(1050px,calc(100% - 36px));
  margin-inline: auto;
}
header {
  background: #0d0f14;
  color: #f3f4f7;
  border-bottom: 1px solid #353951;
}
header .wrap,footer {
  display: flex;
  justify-content: space-between;
  align-items: center;
  gap: 12px;
  flex-wrap: wrap;
  padding-block: 14px;
}
header a {
  color: var(--periwinkle);
}
header strong {
  letter-spacing: -.03em;
}
.straps {
  display: flex;
  flex-wrap: wrap;
  gap: 8px;
  padding-bottom: 12px;
}
.straps span {
  border: 1px solid #515779;
  background: #2b304d;
  color: #f3f4f7;
  padding: 4px 10px;
  border-radius: 30px;
  font-size: .8rem;
  font-weight: 650;
}
.hero {
  margin: 30px 0 19px;
  padding: clamp(24px,5vw,52px);
  border-radius: 23px;
  color: #f3f4f7;
  background: radial-gradient(ellipse at 90% 9%,#462983 0%,transparent 65%),#0d0f14;
}
.hero h1 {
  font-size: clamp(2rem,5.4vw,3.35rem);
  line-height: 1.08;
  letter-spacing: -.055em;
  max-width: 29ch;
  margin: 0;
}
.hero p {
  color: #e2e3f1;
  max-width: 65ch;
  margin: 15px 0 0;
}
.metrics,.grid {
  display: grid;
  gap: 12px;
}
.metrics {
  grid-template-columns: repeat(3,minmax(0,1fr));
  margin-bottom: 12px;
}
.metric,.box {
  background: white;
  border: 1px solid var(--line);
  border-radius: 14px;
  padding: clamp(15px,2.5vw,23px);
  min-width: 0;
}
.metric strong {
  display: block;
  font-size: clamp(1.25rem,3vw,1.9rem);
  letter-spacing: -.045em;
  white-space: nowrap;
}
.metric span,dt,footer {
  color: var(--muted);
  font-size: .88rem;
}
.grid {
  grid-template-columns: 1.15fr 1fr;
}
.box {
  margin-bottom: 12px;
}
h2 {
  margin: 0 0 10px;
  font-size: 1.28rem;
  line-height: 1.15;
  letter-spacing: -.027em;
}
p {
  margin: 10px 0;
}
dl {
  margin: 0;
}
dl div {
  padding: 7px 0;
  border-bottom: 1px solid #ececf5;
}
dd {
  margin: 0;
}
code {
  font-size: .82rem;
  overflow-wrap: anywhere;
  color: #3d296c;
}
ul {
  padding-left: 20px;
  margin: 8px 0;
}
.trail li {
  margin: 8px 0;
}
.trail code {
  display: block;
}
.links {
  display: flex;
  flex-wrap: wrap;
  gap: 10px 18px;
  margin-bottom: 0;
}
summary {
  cursor: pointer;
  font-weight: 700;
  margin-bottom: 10px;
}
footer {
  margin-top: 12px;
  border-top: 1px solid var(--line);
}
@media (max-width:650px) {
  .grid {
    grid-template-columns: 1fr;
  }
  .hero {
    margin-top: 22px;
  }
  .metrics {
    gap: 7px;
  }
  .metric {
    padding: 10px;
  }
  .metric span {
    font-size: .78rem;
  }
  .metric strong {
    white-space: normal;
  }
}
"#

def render (entry : Entry) (site : Bool := false) (rehearsal : Option Rehearsal := none) : String :=
  let txn := fun (label signature : String) =>
    s!"<li>{chainLink "tx" signature label}<code>{escape signature}</code></li>"
  let reports := String.join (entry.reports.toList.zipIdx.map fun (signature, index) => txn s!"Publisher report {index + 1}" signature)
  let styles := if site then "<link rel='stylesheet' href='/oracle/style.css'>" else s!"<style>{css}</style>"
  let markets := if site then "/markets/" else "https://markets.foundraaura.com/markets/"
  s!"<!doctype html>
<html lang='en'>
<head><meta charset=\"utf-8\"><meta name='viewport' content='width=device-width, initial-scale=1'>
<meta name='color-scheme' content='light'><title>Aura Oracle Explorer · Solana devnet</title>{styles}</head>
<body><header><div class='wrap'><strong>Aura Oracle Explorer</strong><a href='{markets}'>Aura Markets</a></div></header>
<main class='wrap'>
<section class='hero' aria-labelledby='title'><div class='straps'><span>Solana devnet</span><span>Verified historical record</span></div>
<h1 id='title'>{escape entry.question}</h1><p>The Lean build checks the recorded Aura fixture and evaluates its rule against the recorded transaction count.</p></section>
<section class='metrics' aria-label='Result summary'>
<div class='metric'><strong>{comma entry.count}</strong><span>Transactions in the observed block</span></div>
<div class='metric'><strong>{entry.reports.size} of 3</strong><span>Publisher reports agreed</span></div>
<div class='metric'><strong>{comma entry.yesPayout}</strong><span>Test lamports paid to Yes</span></div></section>
<div class='grid'>
<section class='box'><h2>Observation and original rule</h2><p>{escape entry.rule}</p><dl>
{fact "Primary source" entry.source}{fact "Observation window" s!"Slots {entry.cutoff}–{entry.windowEnd}"}
{fact "Required transaction count" (toString entry.threshold)}{fact "Observed block slot" (toString entry.block)}{fact "Parent slot" (toString entry.parent)}
{hashFact "Observed blockhash" entry.blockhash}{hashFact "Observation ID" entry.observationId}</dl>
<p class='links'>{chainLink "block" (toString entry.block) "Open source block on Solana Explorer"}</p></section>
<section class='box'><h2>Finalized settlement</h2><dl>
{fact "Network" "Solana devnet (solana:devnet)"}{fact "Recorded outcome" "Yes"}
{fact "Finalized settlement slot" (toString entry.settlementSlot)}
{fact "Yes wallet payout" s!"{comma entry.yesPayout} test lamports"}{fact "No wallet payout" s!"{comma entry.noPayout} test lamports"}
{hashFact "Market account" entry.market}{hashFact "Market settlement program" entry.program}</dl>
<p class='links'>{chainLink "address" entry.market "Market account"}{chainLink "address" entry.program "Market settlement program"}</p></section></div>
<div class='grid'><section class='box trail'><h2>Transaction trail</h2><ul>{txn "Funding" entry.opening}{reports}{txn "Settlement" entry.closing}</ul></section>
<section class='box'><h2>Evidence commitments</h2><dl>
{hashFact "Feed identifier" entry.feed}{hashFact "Evidence SHA-256" entry.evidenceSha256}{hashFact "Terms SHA-256" entry.termsSha256}
{hashFact "Proof artifact SHA-256" artifactSha256}{hashFact "Pinned settlement program SHA-256" programSha256}</dl></section></div>
<section class='box' id='evaluator-status'><h2>Lean oracle evaluator</h2>{deploymentDetails entry}</section>
{(rehearsal.map rehearsalDetails).getD ""}
<section class='box'><h2>Independently check the record</h2><p>The published Aura verifier checks the historical account, two publisher report transactions, closing transaction, and balance changes against pinned devnet RPC observations. This page displays that result and recomputes document commitments in Lean.</p>
<p>After installing dependencies in the tagged source, run <code>npm run verify:aura-market-example -- --replay</code> to use its pinned offline RPC fixture.</p>
<p class='links'><a href='{proofUrl}'>Exact Aura artifact</a><a href='{replayUrl}'>Replay verifier</a><a href='https://markets.foundraaura.com/api/aura-feed?market={escape entry.market}'>Aura settlement feed</a></p></section>
</main><footer class='wrap'><span>Foundra Labs LLC · Aura devnet proof · v0.1.0</span><a href='{releaseFiles}/LICENSE'>Aura source license</a></footer></body></html>"

def selfTest : Bool :=
  sha256 "".toUTF8 == "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855" &&
  sha256 "abc".toUTF8 == "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad" &&
  sha256 "abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq".toUTF8 ==
    "248d6a61d20638b8e5c026930c3e6039a33ce45964ff2167f6ecedd419db06c1" &&
  escape "<a href='\"&'>" == "&lt;a href=&#39;&quot;&amp;&#39;&gt;" &&
  evaluatorDeployment.all validDeployment

end AuraExplorer

private def loadEntry (path : System.FilePath) : IO AuraExplorer.Entry := do
  let bytes ← IO.FS.withFile path .read fun handle => handle.read 16_385
  match AuraExplorer.parseEntry bytes with
  | .ok entry => pure entry
  | .error reason => throw (IO.userError reason)

private def siteFiles (entry : AuraExplorer.Entry) (dir : System.FilePath) : IO (List (System.FilePath × String)) := do
  let bytes ← IO.FS.withFile (dir / "rehearsal-proof.json") .read fun handle => handle.read 16_385
  let rehearsal ← match AuraExplorer.parseRehearsal bytes with
    | .ok rehearsal => pure rehearsal
    | .error reason => throw (IO.userError reason)
  return [(dir / "index.html", AuraExplorer.render entry true (some rehearsal) ++ "\n"),
    (dir / "style.css", AuraExplorer.css)]

def main (args : List String) : IO Unit := do
  unless AuraExplorer.selfTest do throw (IO.userError "SHA-256 or escaping self-test failed.")
  match args with
  | ["--self-test"] => IO.println "SHA-256 and HTML escaping passed."
  | ["--check-evaluator-elf", path] =>
    let some receipt := AuraExplorer.evaluatorDeployment
      | throw (IO.userError "An evaluator deployment receipt is required.")
    let bytes ← IO.FS.withFile path .read fun handle => handle.read (receipt.elfBytes + 1).toUSize
    unless bytes.size == receipt.elfBytes && AuraExplorer.sha256 bytes == receipt.elfSha256 do
      throw (IO.userError "Evaluator ELF differs from the verified devnet deployment receipt.")
    IO.println "The certified evaluator ELF matches the verified devnet deployment receipt."
  | [input] => IO.println (AuraExplorer.render (← loadEntry input))
  | ["--site", input, output] =>
    let files ← siteFiles (← loadEntry input) output
    for (path, contents) in files do IO.FS.writeFile path contents
  | ["--check-site", input, output] =>
    for (path, contents) in ← siteFiles (← loadEntry input) output do
      unless (← IO.FS.readBinFile path) == contents.toUTF8 do
        throw (IO.userError s!"Generated explorer asset differs: {path}. Run npm run build:aura-oracle.")
    IO.println "The Lean-generated explorer HTML and CSS and the pinned rehearsal proof match."
  | _ => throw (IO.userError "Use: lake env lean --run AuraOracleExplorer.lean [--site|--check-site|--check-evaluator-elf] INPUT [DIRECTORY]")
