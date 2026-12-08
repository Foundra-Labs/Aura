import Foundra.AuraBlockOracle
import Lean.Data.Json
import LeanSVM.Sha256
import Std.Data.HashSet

open Lean

namespace AuraBlockPublisher

private def format := "foundra-aura/first-devnet-block/v1"
private def genesis := "EtWTRABZaYq6iMfeYKouRu166VU2xqa1wcaWoxPkrZBG"
private def safeInteger := 9007199254740991
private def sizeLimit := 8388608
private def rule := "Use the first finalized block in the 64-slot window beginning at the cutoff. Count one first signature per transaction, including votes and failed transactions. Record the slot, parent slot, blockhash, and SHA-256 of the transaction signature list as a JSON array. Yes means the count meets or exceeds the minimum."

private def require (condition : Bool) (message : String) : Except String Unit :=
  unless condition do throw message

private def checked {α} (result : Except String α) : IO α :=
  match result with
  | .ok value => pure value
  | .error message => throw (IO.userError message)

private def sha256 (text : String) : String :=
  let digits := "0123456789abcdef".toList.toArray
  String.ofList ((LeanSVM.Sha256.hash text.toUTF8.data.toList).flatMap fun byte =>
    [digits[byte.toNat / 16]!, digits[byte.toNat % 16]!])

private def jsWhitespace (char : Char) : Bool :=
  let n := char.toNat
  (9 ≤ n && n ≤ 13) || (8192 ≤ n && n ≤ 8202) ||
    [32, 160, 5760, 8232, 8233, 8239, 8287, 12288, 65279].contains n

private def targetCount (target : String) : Except String Nat := do
  let chars := target.toLower.toList
  let digits := String.ofList (chars.takeWhile Char.isDigit)
  let suffix := chars.drop digits.length
  let unit := String.ofList (suffix.dropWhile jsWhitespace)
  require (suffix.isEmpty || (suffix.head?.any jsWhitespace &&
    (unit == "transaction" || unit == "transactions"))) "Invalid native block target."
  let some minimum := digits.toNat? | throw "Expected a native block transaction target."
  require (digits == toString minimum && digits.length ≤ 10) "Invalid native block target."
  return minimum

private def termsMinimum (source : String) : Except String Nat := do
  require (source.utf8ByteSize ≤ 4000) "Terms exceed the 4,000-byte limit."
  let terms ← Json.parse source
  let observation ← terms.getObjVal? "observation"
  require ((← terms.getObjValAs? Nat "version") == 1 &&
    (← terms.getObjValAs? String "rule") == rule &&
    (← terms.getObjValAs? String "source") == "Finalized Solana devnet block" &&
    (terms.getObjVal? "marketSource").toOption.all (fun value => value.compress == "null" ||
      value.compress == "false" || value.compress == "0" || value.compress == "\"\"") &&
    (← observation.getObjValAs? String "format") == format) "Expected native Aura v3 block terms."
  let minimum ← targetCount (← terms.getObjValAs? String "target")
  require ((← observation.getObjValAs? Nat "minimumTransactions") == minimum) "Target and observation disagree."
  return minimum

private def base58Bytes (text : String) (bytes : Nat) : Bool := Id.run do
  if text.length < bytes || text.length > bytes * 138 / 100 + 1 then return false
  let alphabet := "123456789ABCDEFGHJKLMNPQRSTUVWXYZabcdefghijkmnopqrstuvwxyz".toList
  let chars := text.toList
  let mut value := 0
  for char in chars do
    let some digit := alphabet.findIdx? (· == char) | return false
    value := value * 58 + digit
  let zeros := (chars.takeWhile (· == '1')).length
  return zeros + (if value == 0 then 0 else value.log2 / 8 + 1) == bytes

private abbrev Rpc := String → Array Json → IO Json

private def httpsRpc (url : String) : IO Rpc := do
  unless url.startsWith "https://" && url.length > 8 && url.length ≤ 2048 &&
      url.toList.all (fun c => c.toNat > 32 && c.toNat < 127 && !"\\\"#@".contains c) do
    throw (IO.userError "Provide an HTTPS devnet RPC URL in AURA_PUBLISHER_RPC.")
  return fun method params => do
    let body := Json.mkObj [("jsonrpc", toJson "2.0"), ("id", toJson (1 : Nat)),
      ("method", toJson method), ("params", .arr params)]
    let command : IO.Process.SpawnArgs := {
      cmd := "curl"
      env := #[("AURA_PUBLISHER_RPC", none)]
      args := #["-q", "--silent", "--fail", "--proto", "=https", "--connect-timeout", "5", "--max-time", "12",
        "--max-filesize", toString sizeLimit, "--header", "Content-Type: application/json",
        "--data-binary", body.compress, "--config", "-"]
    }
    let response ← IO.Process.output command (some ("url = " ++ (toJson url).compress ++ "\n"))
    unless response.exitCode == 0 && response.stdout.utf8ByteSize ≤ sizeLimit do
      throw (IO.userError (method ++ " request failed on the configured RPC."))
    -- Diagnostics deliberately exclude curl stderr, response content and URL credentials.
    checked (do
      let reply ← Json.parse response.stdout |>.mapError (fun _ => method ++ " returned invalid JSON.")
      require ((reply.getObjValAs? Nat "id").toOption == some 1 && (reply.getObjVal? "error").isOk == false)
        (method ++ " failed on the configured RPC.")
      (reply.getObjVal? "result").mapError (fun _ => method ++ " returned no result."))

private def fixtureRpc (text : String) : IO Rpc := do
  let records ← checked (do
    require (text.utf8ByteSize ≤ sizeLimit) "Fixture exceeds the size limit."
    let fixture ← Json.parse text
    require ((← fixture.getObjValAs? String "format") == "foundra-aura/devnet-rpc-fixture/v1") "Unexpected RPC fixture format."
    fixture.getObjValAs? (Array Json) "records")
  return fun method params => checked (do
    let candidates := records.filter fun row =>
      (row.getObjValAs? String "method").toOption == some method &&
      (row.getObjVal? "params").toOption.map Json.compress == some (Json.arr params).compress
    require (candidates.size == 1) ("Expected exactly one fixture result for " ++ method ++ ".")
    candidates[0]!.getObjVal? "result")

private def orderedObject (entries : List (String × Json)) : String :=
  "{" ++ String.intercalate "," (entries.map fun (key, value) =>
    (Json.str key).compress ++ ":" ++ value.compress) ++ "}"

private def observe (rpc : Rpc) (terms : String) (cutoff minimum : Nat) : IO Json := do
  let endSlot := cutoff + 63
  let commitment := Json.mkObj [("commitment", toJson "finalized")]
  let actualGenesis ← rpc "getGenesisHash" #[]
  checked (require (actualGenesis.getStr?.toOption == some genesis) "Use a Solana devnet RPC endpoint.")
  let finalized ← checked ((← rpc "getSlot" #[commitment]).getNat?)
  checked (require (endSlot ≤ finalized && finalized ≤ safeInteger) "Wait for the 64-slot observation window to finalize.")
  let slots ← rpc "getBlocks" #[toJson cutoff, toJson endSlot,
    Json.mkObj [("commitment", toJson "finalized"), ("minContextSlot", toJson endSlot)]]
  let slots ← checked (fromJson? (α := Array Nat) slots)
  checked (require (!slots.isEmpty) "No finalized block in the observation window.")
  let mut previous := cutoff - 1
  for slot in slots do
    checked (require (previous < slot && slot ≤ endSlot) "RPC returned an invalid finalized block list.")
    previous := slot
  let slot := slots[0]!
  let block ← rpc "getBlock" #[toJson slot, Json.mkObj
    [("commitment", toJson "finalized"), ("encoding", toJson "json"),
     ("transactionDetails", toJson "signatures"), ("rewards", toJson false),
     ("maxSupportedTransactionVersion", toJson (0 : Nat))]]
  let parent ← checked (block.getObjValAs? Nat "parentSlot")
  let blockhash ← checked (block.getObjValAs? String "blockhash")
  let signatures ← checked (block.getObjValAs? (Array String) "signatures")
  let distinct := signatures.foldl (fun (seen : Std.HashSet String) signature => seen.insert signature) {}
  checked (require (base58Bytes blockhash 32 && signatures.all (base58Bytes · 64) &&
    distinct.size == signatures.size && parent ≤ safeInteger) "Invalid finalized block hash or first signatures.")
  let some code := Foundra.AuraBlockOracle.evaluate (UInt64.ofNat cutoff) (UInt64.ofNat finalized)
    (UInt64.ofNat slot) (UInt64.ofNat parent) (UInt64.ofNat signatures.size) (UInt64.ofNat minimum)
    | throw (IO.userError "The first finalized block does not link to a parent before cutoff.")
  let verdict := if code == 1 then "yes" else "no"
  let signaturesSha256 := sha256 (toJson signatures).compress
  let document := orderedObject [("format", toJson format), ("cutoff", toJson cutoff), ("slot", toJson slot),
    ("parentSlot", toJson parent), ("blockhash", toJson blockhash), ("signaturesSha256", toJson signaturesSha256),
    ("count", toJson signatures.size), ("minimumTransactions", toJson minimum), ("verdict", toJson verdict)]
  return Json.mkObj [("document", toJson document), ("evidenceSha256", toJson (sha256 document)),
    ("termsSha256", toJson (sha256 terms)), ("slot", toJson slot), ("count", toJson signatures.size), ("verdict", toJson verdict)]

def run (args : List String) : IO UInt32 := do
  let termsFile :: cutoffText :: options := args
    | throw (IO.userError "Usage: aura-block-publisher TERMS.json CUTOFF_SLOT [--fixture FILE|-]")
  let some cutoff := cutoffText.toNat? | throw (IO.userError "Expected a positive integer cutoff slot.")
  checked (require (cutoff > 0 && cutoff + 63 ≤ safeInteger && toString cutoff == cutoffText) "Invalid cutoff slot.")
  let termsBytes ← IO.FS.withFile termsFile .read fun handle => handle.read 4001
  let some terms := String.fromUTF8? termsBytes
    | throw (IO.userError "Terms must use valid UTF-8.")
  let minimum ← checked (termsMinimum terms)
  let rpc ← match options with
    | [] => do
      let some url ← IO.getEnv "AURA_PUBLISHER_RPC" | throw (IO.userError "Set AURA_PUBLISHER_RPC to an HTTPS devnet RPC endpoint.")
      httpsRpc url
    | ["--fixture", file] =>
      if file == "-" then fixtureRpc (← (← IO.getStdin).readToEnd) else fixtureRpc (← IO.FS.readFile file)
    | _ => throw (IO.userError "Use --fixture FILE or --fixture - for offline replay.")
  IO.println (← observe rpc terms cutoff minimum).compress
  return 0

end AuraBlockPublisher

def main (args : List String) : IO UInt32 :=
  try AuraBlockPublisher.run args catch error => do
    IO.eprintln error.toString
    return 1
