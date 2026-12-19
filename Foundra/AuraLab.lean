import Foundra.AuraFiveGuardProof
import Foundra.AuraLabReserve

/-! Stateless V11 devnet experiment. Synthetic instruction data only.
    No account metas accepted. No transfers, enrollment or event writes.
    A 760-byte test image includes an 88-byte prefix, the nine outcome
    words at event layout offsets and three consecutive additional words. -/
set_option warningAsError true
open LeanSVM
namespace Foundra.AuraLab

/-- Return zero for a rejected nine-seat view. For an approved view also
    execute the exact V11 guard. All calls read the same instruction bytes. -/
@[noinline] def primary (sample : AccountView) : SolanaM UInt64 := do
  let w ← AuraObserveEvent.tally sample
  let yes ← AuraFive.feasible sample DirectRange.paidYes
  let no ← AuraFive.feasible sample DirectRange.paidNo
  let tie ← AuraFive.feasible sample AuraChallengeMarket.refundedDispute
  if w != 0 && (yes == (w == DirectRange.paidYes)) &&
      (no == (w == DirectRange.paidNo)) && (tie == (w == AuraChallengeMarket.refundedDispute)) then
    AuraFive.guard sample
    return w
  else
    return 0

theorem primaryExact (s : SvmState) (sample : AccountView) :
    primary sample s = .ok (if AuraFive.Model.accepted (AuraObserveMarket.rows s sample)
      then AuraObserveMarket.ruling s sample else 0) s := by
  simp only [primary,bind,SolanaM.bind,AuraObserveMarket.tallyExact,
    AuraFive.feasibleExact s sample (w := DirectRange.paidYes) (by decide),
    AuraFive.feasibleExact s sample (w := DirectRange.paidNo) (by decide),
    AuraFive.feasibleExact s sample (w := AuraChallengeMarket.refundedDispute) (by decide)]
  change (if AuraFive.Model.accepted (AuraObserveMarket.rows s sample)
    then (do AuraFive.guard sample; pure (AuraObserveMarket.ruling s sample))
    else pure 0 : SolanaM UInt64) s = _
  cases h : AuraFive.Model.accepted (AuraObserveMarket.rows s sample) <;>
    simp [bind,SolanaM.bind,pure,SolanaM.pure,AuraFive.guardStep,h]

@[noinline] def valid (v : UInt64) : Bool :=
  v == 0 || v == 2 || v == 3 || v == 6

def entrypoint (input : Ptr) : SolanaM Unit := do
  let n ← Input.numAccounts input
  SolanaM.require (n == 0) Err.invalidArgument
  let (ix, _) ← Input.parse0 input
  SolanaM.require (ix.len == 760) Err.invalidInstructionData
  let version ← loadU64 ix.ptr 0
  SolanaM.require (version == 11) Err.invalidInstructionData
  let a ← AccountView.readDataU64 ix.ptr 384
  let b ← AccountView.readDataU64 ix.ptr 416
  let c ← AccountView.readDataU64 ix.ptr 448
  let d ← AccountView.readDataU64 ix.ptr 480
  let e ← AccountView.readDataU64 ix.ptr 512
  let f ← AccountView.readDataU64 ix.ptr 544
  let g ← AccountView.readDataU64 ix.ptr 576
  let h ← AccountView.readDataU64 ix.ptr 608
  let i ← AccountView.readDataU64 ix.ptr 640
  let j ← loadU64 ix.ptr 736
  let k ← loadU64 ix.ptr 744
  let l ← loadU64 ix.ptr 752
  SolanaM.require (valid a) Err.invalidInstructionData
  SolanaM.require (valid b) Err.invalidInstructionData
  SolanaM.require (valid c) Err.invalidInstructionData
  SolanaM.require (valid d) Err.invalidInstructionData
  SolanaM.require (valid e) Err.invalidInstructionData
  SolanaM.require (valid f) Err.invalidInstructionData
  SolanaM.require (valid g) Err.invalidInstructionData
  SolanaM.require (valid h) Err.invalidInstructionData
  SolanaM.require (valid i) Err.invalidInstructionData
  SolanaM.require (valid j) Err.invalidInstructionData
  SolanaM.require (valid k) Err.invalidInstructionData
  SolanaM.require (valid l) Err.invalidInstructionData
  let nine ← primary ix.ptr
  let twelve := AuraLabReserve.decideRows a b c d e f g h i j k l
  let out ← stackAlloc 24
  storeU64 out 0 nine
  storeU64 out 8 twelve
  storeU64 out 16 11
  setReturnData out 24

end Foundra.AuraLab
