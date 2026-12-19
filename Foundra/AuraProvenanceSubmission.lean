import Foundra.AuraProvenanceMessage
import Foundra.AuraProvenanceJournalProof
import Foundra.AuraProvenanceTouchProof
import Foundra.AuraProvenancePost
import Foundra.AuraProvenanceWire

/-! Composition of the four-account wire, the journal, both endorsements
    and the single-use V8 writer. Native verification is a runtime premise. -/
set_option warningAsError true
open LeanSVM LeanSVM.Verify
namespace Foundra.AuraProvenance.Submission
open AuraProvenanceJournal (row)
open AuraProvenanceJournal.Proof (Ready Evidence readyIff evidenceIff)
open AuraProvenanceTouch (Transcript NativeAccepted Verification signatureAt)

variable {s t : SvmState} {event journal actor instructions ptr program : Ptr}

private theorem wr (a : Ptr) (err : UInt64) (u : Unit) (x y : SvmState) :
    AccountView.requireWritable a err x = .ok u y ↔
      x.readU8 (a + ABI.accIsWritableOffset) ≠ 0 ∧ y = x :=
  requireWritable_ok_iff ..

private theorem keyEq (a b : Ptr) (err : UInt64) (u : Unit) (x y : SvmState) :
    requireKeyEq a b err x = .ok u y ↔ readPubkey x a = readPubkey x b ∧ y = x :=
  requireKeyEq_ok_iff ..

abbrev position (s : SvmState) (journal ptr : Ptr) :=
  row (AccountView.dataPtr journal) (s.readU64 (ptr + 8))

theorem guarded (sp : s.stackSp = 0x200001000)
    (ok : submit event journal actor instructions ptr program s = .ok () t) :
    let p := position s journal ptr
    Ready s event journal program ∧
    s.readU8 (journal + ABI.accIsWritableOffset) ≠ 0 ∧
    s.readU64 (ptr + 8) < 9 ∧
    readPubkey s (p + 80) = readPubkey s (ptr + 96) ∧
    Evidence s (AccountView.dataPtr journal) (ptr + 64) ∧
    ∃ hashed recorded,
      message program (AccountView.keyPtr event) (AccountView.keyPtr actor) ptr s =
        .ok Message.output hashed ∧
      Transcript hashed instructions program p (p + 40) Message.output ∧
      AuraObservePost.Auth.Eligible hashed event actor ⟨ptr,64⟩ program ∧
      AuraObservePost.publish event actor ⟨ptr,64⟩ program hashed = .ok () recorded ∧
      storeHeads p ptr recorded = .ok () t := by
  simp only [submit,bind_ok_iff,readyIff,wr,loadU64_ok_iff,require_ok_iff,decide_eq_true_eq,
    keyEq,evidenceIff,AuraProvenanceTouch.checkIff] at ok
  obtain ⟨_,_,⟨rd,rfl⟩,_,_,⟨w,rfl⟩,_,_,⟨rfl,rfl⟩,_,_,⟨small,rfl⟩,_,_,⟨key,rfl⟩,
    _,_,⟨evid,rfl⟩,d,u,msg,_,_,⟨trans,rfl⟩,_,v,pub,store⟩ := ok
  have ⟨eq,sp',_,_⟩ := Message.facts sp msg
  subst d
  exact ⟨rd,w,small,key,evid,_,v,msg,trans,((Post.publishIff sp').mp pub).1,pub,store⟩

/-- No valid submission via the supported wire can reach a score write
    without both checks over the precise, domain-bound digest. -/
theorem signedEntry {V : Verification}
    (sp : s.stackSp = 0x200001000)
    (a : Message.InputSpan program 32) (b : Message.InputSpan (AccountView.keyPtr event) 32)
    (c : Message.InputSpan (AccountView.keyPtr actor) 32) (d : Message.InputSpan ptr 160)
    (count : s.readU64 AuraObserveMarket.Wire.input = 4)
    (parse : Input.parse4 AuraObserveMarket.Wire.input s =
      .ok (event,journal,actor,instructions,⟨ptr,160⟩,program) s)
    (native : ∀ u, message program (AccountView.keyPtr event) (AccountView.keyPtr actor)
      ptr s = .ok Message.output u → NativeAccepted u instructions V)
    (ok : entrypoint AuraObserveMarket.Wire.input s = .ok () t) :
    let p := position s journal ptr
    let base := AccountView.dataPtr instructions + 42
    ∃ u, u.readBytes Message.output 32 =
      Sha256.hash (Message.inputBytes s program (AccountView.keyPtr event) (AccountView.keyPtr actor) ptr) ∧
      V (u.readU64 (p + 32)) (readPubkey u p) (readPubkey u Message.output)
        (signatureAt u (base + 63)) ∧
      V (u.readU64 (p + 40 + 32)) (readPubkey u (p + 40)) (readPubkey u Message.output)
        (signatureAt u (base + 160)) := by
  rw [Wire.submitEntry count parse] at ok
  obtain ⟨_,_,_,_,_,u,_,msg,trans,_⟩ := guarded sp ok
  exact ⟨u,Message.exactDigest sp a b c d msg,AuraProvenanceTouch.verifiedBoth (native u msg)
    ((AuraProvenanceTouch.checkIff ()).mpr ⟨trans,rfl⟩)⟩

end Foundra.AuraProvenance.Submission
