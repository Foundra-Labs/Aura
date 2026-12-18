import Foundra.AuraScoreSafety
import Foundra.AuraScoreAuth

/-! Connect the verified handlers to V6 instruction layouts. -/
set_option warningAsError true
open LeanSVM LeanSVM.Verify
namespace Foundra.AuraScoreMarket.Safety

abbrev instructionLength := record + ((recordSize + ABI.accStrideRoundAdd) &&& ABI.align8Mask)
abbrev instruction := instructionLength + 8
abbrev programId := instruction + 8

/-- The actual one-account wire layout reaches finalize without either
    beneficiary, a signer flag, or a relayer role among the instruction accounts. -/
theorem oneAccount {s : SvmState}
    (count : s.readU64 input = 1)
    (full : s.readU8 record = ABI.nonDupMarker)
    (size : s.readU64 (record + ABI.accDataLenOffset) = recordSize)
    (len : s.readU64 instructionLength = 8)
    (op : s.readU64 instruction = 3) :
    entrypoint input s = finalize record programId s := by
  have accounts : Input.numAccounts input s = .ok 1 s := by
    simp only [Input.numAccounts, rawLoadU64, count]
  have cursor : AccountView.nextCursor (Input.firstAccount input) s = .ok instructionLength s := by
    apply (nextCursor_ok_iff ..).mpr
    refine ⟨rfl, ?_⟩
    rw [show Input.firstAccount input = record by rfl, full, size]
    decide
  have skip : Input.skipAccounts instructionLength (1 - 1) s = .ok instructionLength s := by
    rw [Input.skipAccounts, dite_eq_left (by decide)]
    rfl
  have enough : SolanaM.require (decide ((1 : UInt64) >= 1)) Err.notEnoughAccountKeys s =
      .ok () s := by rfl
  have parse : Input.parse1 input s =
      .ok (record, ⟨instruction, 8⟩, programId) s := by
    simp only [Input.parse1, bind, SolanaM.bind, accounts, enough, cursor, skip, rawLoadU64, len]
    <;> rfl
  have command : loadU64 instruction 0 s = .ok 3 s := by
    simp only [loadU64, rawLoadU64, UInt64.add_zero, op]
  simp only [entrypoint, bind, SolanaM.bind, accounts, parse, SolanaM.require, show ((1 : UInt64) == 4) = false by decide,
    show ((1 : UInt64) == 2) = false by decide, Bool.false_eq_true,
    beq_self_eq_true, ↓reduceIte, SolanaM.pure, command]
  <;> rfl

abbrev lengthAddr := wallet + 10336
abbrev commandAddr := lengthAddr + 8
abbrev programAddr := commandAddr + 16

/-- A release needs the escrow and one zero-data recipient. No third
    account, recipient signature, authority, or special payer is checked. -/
structure Wire (s : SvmState) (side : UInt64) : Prop where
  count : s.readU64 input = 2
  first : s.readU8 record = ABI.nonDupMarker
  size : s.readU64 (record + ABI.accDataLenOffset) = recordSize
  recipient : s.readU8 wallet = ABI.nonDupMarker
  zero : s.readU64 (wallet + ABI.accDataLenOffset) = 0
  len : s.readU64 lengthAddr = 16
  op : s.readU64 commandAddr = 6
  selection : s.readU64 (commandAddr + 8) = side

theorem Wire.entry {s : SvmState} {side : UInt64} (w : Wire s side) :
    entrypoint input s = release record wallet programAddr side s := by
  have accounts : Input.numAccounts input s = .ok 2 s := by
    simp only [Input.numAccounts, rawLoadU64, w.count]
  have first : AccountView.nextCursor (Input.firstAccount input) s = .ok wallet s := by
    apply (nextCursor_ok_iff ..).mpr
    refine ⟨rfl, ?_⟩
    rw [show Input.firstAccount input = record by rfl,w.first,w.size]
    decide
  have second : AccountView.nextCursor wallet s = .ok lengthAddr s := by
    apply (nextCursor_ok_iff ..).mpr
    refine ⟨rfl, ?_⟩
    rw [w.recipient,w.zero]
    decide
  have skip : Input.skipAccounts lengthAddr (2 - 2) s = .ok lengthAddr s := by
    rw [Input.skipAccounts, dite_eq_left (by decide)]
    rfl
  have enough : SolanaM.require (decide ((2 : UInt64) >= 2)) Err.notEnoughAccountKeys s =
      .ok () s := by rfl
  have parse : Input.parse2 input s =
      .ok (record, wallet, ⟨commandAddr, 16⟩, programAddr) s := by
    simp only [Input.parse2, bind, SolanaM.bind, accounts, enough, first, second, skip, rawLoadU64, w.len]
    <;> rfl
  have op : loadU64 commandAddr 0 s = .ok 6 s := by
    simp only [loadU64, rawLoadU64, UInt64.add_zero, w.op]
  have select : loadU64 commandAddr 8 s = .ok side s := by
    simp only [loadU64, rawLoadU64, w.selection]
  simp only [entrypoint, bind, SolanaM.bind, accounts, parse, SolanaM.require,
    show ((2 : UInt64) == 4) = false by decide, show ((16 : UInt64) == 88) = false by decide,
    show ((16 : UInt64) == 64) = false by decide,
    Bool.false_eq_true, beq_self_eq_true, ↓reduceIte, SolanaM.pure, op, select]
  <;> rfl

variable {s post : SvmState} {x y side : UInt64}

theorem finalizedPrediction (count : s.readU64 input = 1)
    (full : s.readU8 record = ABI.nonDupMarker)
    (size : s.readU64 (record + ABI.accDataLenOffset) = recordSize)
    (len : s.readU64 instructionLength = 8) (op : s.readU64 instruction = 3)
    (sp : s.stackSp = 0x200001000) (truth : HonestRow s x y)
    (ok : entrypoint input s = .ok () post) :
    s.readU64 (field AuraChallengeMarket.resolveByOffset) ≤ s.slot ∧
    Safe (post.readU64 (field 0)) x y ∧ post.readU64 (field DirectRange.finalSlotOffset) = s.slot := by
  rw [oneAccount count full size len op] at ok
  exact finalizeSafe sp truth ok

theorem paidPrediction (wire : Wire s side)
    (sp : s.stackSp = 0x200001000) (truth : HonestRow s x y)
    (ok : entrypoint input s = .ok () post) :
    Safe (s.readU64 (field 0)) x y ∧ side < 2 ∧
    readPubkey s (AccountView.keyPtr wallet) =
      readPubkey s (data + AuraIndependentMarket.recipientOffset side) ∧
    s.readU64 (field (AuraIndependentMarket.releasedOffset side)) = 0 ∧
    post.readU64 (field (AuraIndependentMarket.releasedOffset side)) = 1 ∧
    (post.readU64 (balance wallet)).toNat = (s.readU64 (balance wallet)).toNat + due s side ∧
    (post.readU64 (balance record)).toNat + due s side = (s.readU64 (balance record)).toNat := by
  rw [wire.entry] at ok
  exact releaseSafe sp truth ok

/-- Removing the source assumption would make the theorem false. The same
    on-chain observations are compatible with a different external score. -/
theorem falseConsensus :
    AuraScoreRule.decideScore 3 1 1 1 3 1 1 3 1 1 3 = DirectRange.paidNo ∧
    ¬ Safe DirectRange.paidNo 3 1 := by
  constructor
  · decide
  · simp [Safe,AuraScoreRule.Correct,DirectRange.paidNo,DirectRange.paidYes,
      AuraChallengeMarket.refundedDispute]

end Foundra.AuraScoreMarket.Safety
