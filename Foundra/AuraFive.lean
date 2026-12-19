import Foundra.AuraProvenance
import Foundra.AuraFiveGuard

/-! V11. The three irreversible paths all recompute the same audit from
    the event account used by that operation. The caller supplies no
    failure list, quorum flag or auditor key. V9 admissions, funding and
    signed observation handling remain byte-compatible. The only new input to the decision is the
    additional failure case built into the program, never a caller flag. -/
set_option warningAsError true
open LeanSVM
namespace Foundra.AuraFive
open AuraProvenance (admit submit)
open AuraProvenanceJournal (ready)

@[noinline] def inspectEvent (event : AccountView) : SolanaM Unit := do
  AccountView.requireNonDup event
  let size ← AccountView.dataLen event
  SolanaM.require (size == 672) Err.invalidAccountData
  guard event

def entrypoint (input : Ptr) : SolanaM Unit := do
  let n ← Input.numAccounts input
  if n == 6 then
    let (record, yes, no, system, event, journal, ix, program) ← Input.parse6 input
    SolanaM.require (ix.len == 496) Err.invalidInstructionData
    let op ← loadU64 ix.ptr 0
    SolanaM.require (op == 1) Err.invalidInstructionData
    ready event journal program
    AuraObserveMarket.openMarket record yes no system event ix program
  else if n == 4 then
    let (event, journal, actor, other, ix, program) ← Input.parse4 input
    if ix.len == 128 then
      admit event journal actor other ix.ptr program
    else
      SolanaM.require (ix.len == 160) Err.invalidInstructionData
      submit event journal actor other ix.ptr program
  else if n == 3 then
    let (record, wallet, event, ix, program) ← Input.parse3 input
    SolanaM.require (ix.len == 16) Err.invalidInstructionData
    let op ← loadU64 ix.ptr 0
    SolanaM.require (op == 6) Err.invalidInstructionData
    let side ← loadU64 ix.ptr 8
    inspectEvent event
    AuraObserveMarket.release record wallet event program side
  else if n == 1 then
    let (event, ix, program) ← Input.parse1 input
    SolanaM.require (ix.len == 40) Err.invalidInstructionData
    inspectEvent event
    AuraObserveEvent.freeze event ix.ptr program
  else
    SolanaM.require (n == 2) Err.invalidArgument
    let (record, other, ix, program) ← Input.parse2 input
    if ix.len == 344 then
      AuraProvenanceJournal.initBoth record other ix.ptr program
    else if ix.len == 88 then
      AuraObserveMarket.submit record other ix program
    else if ix.len == 64 then
      AuraObserveMarket.attest record other ix program
    else
      SolanaM.require (ix.len == 8) Err.invalidInstructionData
      let op ← loadU64 ix.ptr 0
      SolanaM.require (op == 3) Err.invalidInstructionData
      inspectEvent other
      AuraObserveMarket.finalize record other program

end Foundra.AuraFive
