import Foundra.AuraEarned
import LeanSVM.Verify.Pure
import LeanSVM.Verify.Specs

set_option warningAsError true

open LeanSVM LeanSVM.Verify
namespace Foundra.AuraEarned

private theorem recordPure (account program : Ptr) :
    PureM (PercolatorVote.checkSized account program recordSize) := by
  unfold PercolatorVote.checkSized
  exact PureM.bind (PureM.requireNonDup account PercolatorVote.GErr.aliased) fun _ =>
    PureM.bind (PureM.isWritable _) fun _ => PureM.bind (PureM.require _ _) fun _ =>
    PureM.bind (PureM.pubkeyEq _ _) fun _ => PureM.bind (PureM.require _ _) fun _ =>
    PureM.bind (PureM.dataLen _) fun _ => PureM.require _ _

private theorem skipCheck {guard : SolanaM Unit} (noWrite : PureM guard)
    {next : Unit → SolanaM Unit} {s t : SvmState} (ok : (guard >>= next) s = .ok () t) :
    next () s = .ok () t := by
  obtain ⟨⟨⟩, _, checked, continued⟩ := (bind_ok_iff ..).mp ok
  rwa [noWrite.eq_state checked] at continued

/-- On an initialized record the initialization branch is unreachable.
    The original second account must sign, the instruction must name this
    proposal, and dispatch starts from the original machine state. -/
theorem authorizedUpdate {input data ix account actor program : Ptr} {s t : SvmState}
    (parse : Input.parse2 input s = .ok (account,actor,(⟨ix,64⟩ : LeanSVM.ByteSlice),program) s)
    (layout : data = AccountView.dataPtr account) (init : s.readU64 data = 1)
    (ok : entrypoint input s = .ok () t) :
    s.mem actor = ABI.nonDupMarker ∧ s.readU8 (actor + ABI.accIsSignerOffset) ≠ 0 ∧
    readPubkey s (data + proposalOffset) = readPubkey s (ix + 32) ∧
    update data (AccountView.keyPtr actor) (s.readU64 ix) (s.readU64 (ix + 8))
      (s.readU64 (ix + 16)) (s.readU64 (ix + 24)) s = .ok () t := by
  unfold entrypoint at ok
  obtain ⟨_,_,count,ok⟩ := (bind_ok_iff ..).mp ok
  rw [(PureM.numAccounts _).eq_state count] at ok
  have pair := skipCheck (PureM.require _ _) ok
  obtain ⟨_,_,parsed,step⟩ := (bind_ok_iff ..).mp pair
  rw [parse] at parsed
  cases parsed
  dsimp only at step
  rw [← layout] at step
  have sized := skipCheck (PureM.require _ _) step
  have checked := skipCheck (recordPure account program) sized
  simp only [bind_ok_iff, loadU64_ok_iff, UInt64.add_zero] at checked
  obtain ⟨_,_,⟨rfl,rfl⟩,_,_,⟨rfl,rfl⟩,_,_,⟨rfl,rfl⟩,_,_,⟨rfl,rfl⟩,_,_,⟨rfl,rfl⟩,branch⟩ := checked
  rw [init] at branch
  split at branch
  · simp only [bind_ok_iff, require_ok_iff] at branch
    obtain ⟨_,_,_,_,_,⟨impossible,_⟩,_⟩ := branch
    contradiction
  · have current := skipCheck (PureM.require _ _) branch
    obtain ⟨⟨⟩,_,dup,rest⟩ := (bind_ok_iff ..).mp current
    obtain ⟨free, rfl⟩ := (requireNonDup_ok_iff actor Err.invalidAccountData ..).mp dup
    obtain ⟨⟨⟩,_,sign,rest⟩ := (bind_ok_iff ..).mp rest
    obtain ⟨signed, rfl⟩ := (requireSigner_ok_iff actor Err.missingRequiredSignature ..).mp sign
    obtain ⟨⟨⟩,_,linked,action⟩ := (bind_ok_iff ..).mp rest
    obtain ⟨proposal, rfl⟩ := (requireKeyEq_ok_iff ..).mp linked
    exact ⟨free, signed, proposal, action⟩

/-- Every accepted call dispatches exactly one of the two operations on
    the job and report data from the serialized instruction. -/
theorem entryEffect {input data ix account actor program : Ptr} {s t : SvmState}
    (parse : Input.parse2 input s = .ok (account,actor,(⟨ix,64⟩ : LeanSVM.ByteSlice),program) s)
    (layout : data = AccountView.dataPtr account) (init : s.readU64 data = 1)
    (ok : entrypoint input s = .ok () t) :
    let op := s.readU64 ix
    let j := s.readU64 (ix + 8)
    let x := s.readU64 (ix + 16)
    let y := s.readU64 (ix + 24)
    j < 8 ∧ ((op = 1 ∧ claim data (AccountView.keyPtr actor) j x y s = .ok () t) ∨
             (op = 2 ∧ cast data (AccountView.keyPtr actor) j x y s = .ok () t)) := by
  have action := (authorizedUpdate parse layout init ok).2.2.2
  simp only [update, bind_ok_iff, require_ok_iff, decide_eq_true_eq, beq_iff_eq] at action
  obtain ⟨_,_,⟨valid,rfl⟩,dispatched⟩ := action
  refine ⟨valid,?_⟩
  split at dispatched
  · exact .inl ⟨by assumption, dispatched⟩
  · simp only [bind_ok_iff, require_ok_iff, beq_iff_eq] at dispatched
    obtain ⟨_,_,⟨op,rfl⟩,ballot⟩ := dispatched
    exact .inr ⟨op,ballot⟩

end Foundra.AuraEarned
