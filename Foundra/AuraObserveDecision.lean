import Foundra.AuraObserveTally
import LeanSVM.Verify.Specs

/-! Exact characterization of the record read by both settlement handlers.
The advisory votes, proposals and challenges do not occur in the rule. -/
set_option warningAsError true
open LeanSVM LeanSVM.Verify
namespace Foundra.AuraObserveMarket

def Identity (s : SvmState) (event program key roster terms : Ptr) : Prop :=
  s.mem event = ABI.nonDupMarker ∧
  readPubkey s (AccountView.ownerPtr event) = readPubkey s program ∧
  s.readU64 (event + ABI.accDataLenOffset) = 672 ∧
  readPubkey s (AccountView.keyPtr event) = readPubkey s key ∧
  readPubkey s (AccountView.dataPtr event + 48) = readPubkey s roster ∧
  readPubkey s (AccountView.dataPtr event + 16) = readPubkey s terms ∧
  word s event 0 = schemaVersion

def Window (s : SvmState) (event cutoff deadline : UInt64) : Prop :=
  word s event 80 = cutoff ∧ word s event 88 = deadline ∧
  word s event 80 < word s event 88

def Certified (s : SvmState) (event : AccountView) : Prop :=
  word s event 8 = 1 ∧ ruling s event ≠ 0

def Bound (s : SvmState) (record event program : Ptr) : Prop :=
  Identity s event program (AccountView.dataPtr record + eventOffset)
    (AccountView.dataPtr record + rosterOffset)
    (AccountView.dataPtr record + AuraProofMarket.termsOffset) ∧
  Window s event (word s record DirectRange.cutoffOffset)
    (word s record AuraChallengeMarket.resolveByOffset) ∧ Certified s event

variable {s t : SvmState} {record event program key roster terms : Ptr}
  {a b v : UInt64}

private theorem keyOK (p q : Ptr) (e : UInt64) (u : Unit) (x y : SvmState) :
    requireKeyEq p q e x = .ok u y ↔ readPubkey x p = readPubkey x q ∧ y = x :=
  requireKeyEq_ok_iff ..

private theorem ndOK (p : Ptr) (e : UInt64) (u : Unit) (x y : SvmState) :
    AccountView.requireNonDup p e x = .ok u y ↔ x.mem p = ABI.nonDupMarker ∧ y = x :=
  requireNonDup_ok_iff ..

theorem identityIff (u : Unit) :
    checkIdentity event program key roster terms s = .ok u t ↔
      Identity s event program key roster terms ∧ t = s := by
  simp only [checkIdentity,ForecastMarket.requireOwnedAccount,AccountView.dataLen,
    AccountView.readDataU64,bind_ok_iff,ndOK,keyOK,rawLoadU64_ok_iff,
    require_ok_iff,beq_iff_eq,Identity,word]
  constructor
  · rintro ⟨_,_,⟨_,_,⟨nd,rfl⟩,_,_,⟨own,rfl⟩,_,_,⟨rfl,rfl⟩,len,rfl⟩,
      _,_,⟨id,rfl⟩,_,_,⟨auth,rfl⟩,_,_,⟨commit,rfl⟩,_,_,⟨rfl,rfl⟩,ver,rfl⟩
    exact ⟨⟨nd,own,len,id,auth,commit,ver⟩,rfl⟩
  · rintro ⟨⟨nd,own,len,id,auth,commit,ver⟩,rfl⟩
    exact ⟨(),_,⟨(),_,⟨nd,rfl⟩,(),_,⟨own,rfl⟩,_,_,⟨rfl,rfl⟩,len,rfl⟩,
      (),_,⟨id,rfl⟩,(),_,⟨auth,rfl⟩,(),_,⟨commit,rfl⟩,_,_,⟨rfl,rfl⟩,ver,rfl⟩

theorem windowIff (u : Unit) :
    checkWindow event a b s = .ok u t ↔ Window s event a b ∧ t = s := by
  simp only [checkWindow,AccountView.readDataU64,rawLoadU64,bind,SolanaM.bind,require_ok_iff,
    Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,Window,word,and_assoc]

theorem scoreIff :
    score event s = .ok v t ↔ Certified s event ∧ v = ruling s event ∧ t = s := by
  have counts (k : UInt64) (u z : SvmState) :
      AuraObserveEvent.tally event u = .ok k z ↔ k = ruling u event ∧ z = u := by
    rw [tallyExact, SvmStep.ok.injEq]
    exact and_congr eq_comm eq_comm
  simp only [score, AccountView.readDataU64, rawLoadU64_ok_iff, bind_ok_iff, counts,
    require_ok_iff, pure_ok_iff, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, Certified, word]
  constructor
  · rintro ⟨_,_,⟨rfl,rfl⟩,_,_,⟨rfl,rfl⟩,_,_,⟨ok,rfl⟩,done⟩
    exact ⟨ok,done⟩
  · rintro ⟨ok,done⟩
    exact ⟨_,_,⟨rfl,rfl⟩,_,_,⟨rfl,rfl⟩,(),_,⟨ok,rfl⟩,done⟩

theorem decisionIff :
    decision record event program s = .ok v t ↔
      Bound s record event program ∧ v = ruling s event ∧ t = s := by
  simp only [decision,bind_ok_iff,identityIff,AccountView.readDataU64,
    rawLoadU64_ok_iff,windowIff,scoreIff,Bound,word]
  constructor
  · rintro ⟨_,_,⟨id,rfl⟩,_,_,⟨rfl,rfl⟩,_,_,⟨rfl,rfl⟩,_,_,⟨time,rfl⟩,ok,step⟩
    exact ⟨⟨id,time,ok⟩,step⟩
  · rintro ⟨⟨id,time,ok⟩,step⟩
    exact ⟨(),_,⟨id,rfl⟩,_,_,⟨rfl,rfl⟩,_,_,⟨rfl,rfl⟩,(),_,⟨time,rfl⟩,ok,step⟩

end Foundra.AuraObserveMarket
