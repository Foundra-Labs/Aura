import Foundra.AuraProvenanceJournal
import Foundra.AuraProvenanceTouch
import Foundra.AuraProvenanceEarned
import Foundra.AuraObserveMarket

/-! V9 uses a separate program address and the V8 event and wager layouts.
    Only a completed, dual-endorsed observation can reach the V8 row writer.
    Payment and locking use the original executable handlers verbatim. -/
set_option warningAsError true
open LeanSVM
namespace Foundra.AuraProvenance
open AuraProvenanceJournal (row linked ready credentials evidence)

-- Each triad is tied to one earned record and its source board.
-- A new triad must use a different record AND a different source board.
@[noinline] def separate (p record board : Ptr) : SolanaM Unit := do
  requireKeyNe (p + 112) record Err.invalidArgument
  requireKeyNe (p + 144) board Err.invalidArgument

@[noinline] def groups (data i record board : Ptr) : SolanaM Unit := do
  if i % 3 == 0 then
    if i >= 3 then separate (row data 0) record board
    if i >= 6 then separate (row data 3) record board
  else
    let leader := row data (i - i % 3)
    requireKeyEq (leader + 112) record Err.invalidArgument
    requireKeyEq (leader + 144) board Err.invalidArgument

-- The final commitment replaces the provisional wallet-only hash
-- before any market can be funded. The two parties sign this value.
@[noinline] def commit (e p : Ptr) : SolanaM Unit := do
  let d ← stackAlloc 32
  storeU64 d 0 (e + 96)
  storeU64 d 8 288
  storeU64 d 16 p
  storeU64 d 24 AuraProvenanceJournal.size
  let digest ← stackAlloc 32
  let code ← sha256 d 2 digest
  SolanaM.require (code == 0) Err.invalidArgument
  pubkeyCopy (e + 48) digest

@[noinline] def registerKeys (data e ptr i record board : Ptr) : SolanaM Unit := do
  let dest := row data i
  memcpy dest (ptr + 16) 112
  pubkeyCopy (dest + 112) record
  pubkeyCopy (dest + 144) board
  storeU64 data 40 (i + 1)
  if i == 8 then commit e data else return ()

@[noinline] def admit (event journal actor earned : AccountView) (ptr program : Ptr) :
    SolanaM Unit := do
  PublicMarket.writableOwned event program 672
  linked event journal program
  AccountView.requireWritable journal
  AccountView.requireNonDup actor
  AccountView.requireSigner actor
  let data := AccountView.dataPtr journal
  let e := AccountView.dataPtr event
  let op ← loadU64 ptr 0
  let i ← loadU64 ptr 8
  let next ← loadU64 data 40
  SolanaM.require (op == 11 && i == next && i < 9) Err.invalidInstructionData
  let key := AccountView.keyPtr actor
  requireKeyEq key (AuraObservePost.keyAt e i) Err.invalidArgument
  AuraProvenanceEarned.check earned key i
  let record := AccountView.keyPtr earned
  let board := AccountView.dataPtr earned + AuraEarned.boardOffset
  groups data i record board
  credentials data (ptr + 16)
  let cutoff ← loadU64 e 80
  let now ← getClockSlot
  SolanaM.require (now < cutoff) PositionTrading.outsideTradingWindow
  registerKeys data e ptr i record board

-- Two native signatures cover SHA-256(program || event || wallet || ix).
-- All slices have fixed sizes. The last 96 bytes of ix contain the sample
-- identifier, prior enrollment head and new observation head in order.
@[inline] def message (program key wallet ptr : Ptr) : SolanaM Ptr := do
  let d ← stackAlloc 64
  storeU64 d 0 program
  storeU64 d 8 32
  storeU64 d 16 key
  storeU64 d 24 32
  storeU64 d 32 wallet
  storeU64 d 40 32
  storeU64 d 48 ptr
  storeU64 d 56 160
  let digest ← stackAlloc 32
  let code ← sha256 d 4 digest
  SolanaM.require (code == 0) Err.invalidArgument
  return digest

@[noinline] def storeHeads (p ptr : Ptr) : SolanaM Unit := do
  pubkeyCopy (p + 176) (ptr + 64)
  pubkeyCopy (p + 208) (ptr + 128)

@[noinline] def submit (event journal actor instructions : AccountView) (ptr program : Ptr) :
    SolanaM Unit := do
  ready event journal program
  AccountView.requireWritable journal
  let data := AccountView.dataPtr journal
  let i ← loadU64 ptr 8
  SolanaM.require (i < 9) Err.invalidInstructionData
  let p := row data i
  requireKeyEq (p + 80) (ptr + 96) Err.invalidArgument
  evidence data (ptr + 64)
  let digest ← message program (AccountView.keyPtr event) (AccountView.keyPtr actor) ptr
  AuraProvenanceTouch.check instructions program p (p + 40) digest
  AuraObservePost.publish event actor ⟨ptr,64⟩ program
  storeHeads p ptr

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
    AuraObserveMarket.release record wallet event program side
  else if n == 1 then
    let (event, ix, program) ← Input.parse1 input
    SolanaM.require (ix.len == 40) Err.invalidInstructionData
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
      AuraObserveMarket.finalize record other program

end Foundra.AuraProvenance
