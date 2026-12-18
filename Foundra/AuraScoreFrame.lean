import Foundra.AuraScoreMarket
import LeanSVM.Verify.Specs

/-! The proposal search only reads vote data. Hashing the candidate score
    may change the stack, but preserves every account and instruction byte. -/
set_option warningAsError true
open LeanSVM LeanSVM.Verify
namespace Foundra.AuraScoreMarket

private theorem challengedReadOnly {p : Ptr} {b : Bool} {s t : SvmState}
    (ok : AuraChallengeMarket.challenged p s = .ok b t) : t = s := by
  simp only [AuraChallengeMarket.challenged, bind, SolanaM.bind, loadU64, rawLoadU64,
    pure, SolanaM.pure, SvmStep.ok.injEq] at ok
  exact ok.2.symm

private theorem proposalReadOnly {p q : Ptr} {s t : SvmState}
    (ok : AuraChallengeMarket.proposalAt p s = .ok q t) : t = s := by
  have matchReadOnly {i j k : UInt64} {u w : SvmState}
      (r : AuraProofMarket.matchingVerdict i j u = .ok k w) : w = u := by
    rw [AuraProofMarket.matchingVerdictReadsExactPair] at r
    exact (SvmStep.ok.inj r).2.symm
  unfold AuraChallengeMarket.proposalAt at ok
  obtain ⟨_,u,r,ok⟩ := (bind_ok_iff ..).mp ok
  split at ok
  · exact ((pure_ok_iff ..).mp ok).2.trans (matchReadOnly r)
  obtain ⟨_,w,r',ok⟩ := (bind_ok_iff ..).mp ok
  split at ok
  · exact ((pure_ok_iff ..).mp ok).2.trans ((matchReadOnly r').trans (matchReadOnly r))
  obtain ⟨_,z,r'',ok⟩ := (bind_ok_iff ..).mp ok
  rw [((pure_ok_iff ..).mp ok).2,matchReadOnly r'',matchReadOnly r',matchReadOnly r]

private theorem descriptorFrame {d off w x : UInt64} {u : Unit} {s t : SvmState}
    (bound : d.toNat ≤ 0x200001000) (index : off.toNat ≤ 24)
    (ok : storeU64 d off w s = .ok u t) (hi : 0x400000000 ≤ x) :
    t.stackSp = s.stackSp ∧ t.mem x = s.mem x := by
  rw [(storeU64_ok_iff ..).mp ok]
  refine ⟨rfl,writeU64_stack_preserves_acc_mem _ _ _ _ ?_ (UInt64.le_iff_toNat_le.mp hi)⟩
  rw [u64_add_toNat_noWrap (by omega)]
  change _ ≤ 0x300000000
  omega

private theorem digestFrame {d out rc x : UInt64} {s t : SvmState}
    (dlo : 0 < d.toNat) (lo : 0 < out.toNat) (up : out.toNat ≤ 0x200001000)
    (ok : LeanSVM.sha256 d 2 out s = .ok rc t) (hi : 0x400000000 ≤ x) :
    t.mem x = s.mem x := by
  have dn : d ≠ 0 := by intro h; rw [h,UInt64.toNat_zero] at dlo; omega
  have onz : out ≠ 0 := by intro h; rw [h,UInt64.toNat_zero] at lo; omega
  obtain ⟨u,hash,_,frame⟩ := (sysSha256_spec d 2 out s).2 onz (.inr dn) (by decide) (by omega)
  unfold LeanSVM.sha256 at ok
  rw [hash] at ok
  cases ok
  have hx : 0x400000000 ≤ x.toNat := UInt64.le_iff_toNat_le.mp hi
  exact frame x (.inr (by omega))

theorem candidateFrame {data v : UInt64} {s t : SvmState} (sp : 0x200000100 ≤ s.stackSp)
    (top : s.stackSp ≤ 0x200001000) (ok : candidate data s = .ok v t)
    (x : Ptr) (hi : 0x400000000 ≤ x) : t.mem x = s.mem x := by
  unfold candidate at ok
  obtain ⟨_,s₁,dispute,ok⟩ := (bind_ok_iff ..).mp ok
  have sameInput := challengedReadOnly dispute
  subst s₁
  obtain ⟨pair,s₂,found,ok⟩ := (bind_ok_iff ..).mp ok
  split at ok
  · cases ok; exact congrArg (fun z : SvmState => z.mem x) (proposalReadOnly found)
  obtain ⟨d,a,alloc,ok⟩ := (bind_ok_iff ..).mp ok
  obtain ⟨_,b,one,ok⟩ := (bind_ok_iff ..).mp ok
  obtain ⟨_,c,two,ok⟩ := (bind_ok_iff ..).mp ok
  obtain ⟨_,e,three,ok⟩ := (bind_ok_iff ..).mp ok
  obtain ⟨_,f,four,ok⟩ := (bind_ok_iff ..).mp ok
  obtain ⟨out,g,digest,ok⟩ := (bind_ok_iff ..).mp ok
  obtain ⟨rc,k,hashed,ok⟩ := (bind_ok_iff ..).mp ok
  obtain ⟨_,m,checked,ok⟩ := (bind_ok_iff ..).mp ok
  obtain ⟨_,n,compared,ok⟩ := (bind_ok_iff ..).mp ok
  have endRead : t = n := by
    split at ok
    · exact ((pure_ok_iff ..).mp ok).2
    · exact ((loadU64_ok_iff ..).mp ok).2
  rw [endRead,((pubkeyEq_ok_iff ..).mp compared).2,((require_ok_iff ..).mp checked).2]
  obtain ⟨dLoc,aStep⟩ := (stackAlloc_ok_iff ..).mp alloc
  have same := proposalReadOnly found
  have lo : 0x200000100 ≤ s.stackSp.toNat := UInt64.le_iff_toNat_le.mp sp
  have up : s.stackSp.toNat ≤ 0x200001000 := UInt64.le_iff_toNat_le.mp top
  have alignment : ((32 : UInt64) + 7) &&& 0xFFFFFFFFFFFFFFF8 = 32 := by decide
  have len : (32 : UInt64).toNat = 32 := rfl
  have dNat : d.toNat = s.stackSp.toNat - 32 := by
    rw [dLoc, same, alignment, u64_sub_toNat_noWrap (by omega), len]
  have bound : d.toNat ≤ 0x200001000 := by omega
  obtain ⟨sb,fb⟩ := descriptorFrame bound (by decide) one hi
  obtain ⟨sc,fc⟩ := descriptorFrame bound (by decide) two hi
  obtain ⟨se,fe⟩ := descriptorFrame bound (by decide) three hi
  obtain ⟨sf,ff⟩ := descriptorFrame bound (by decide) four hi
  obtain ⟨outLoc,gStep⟩ := (stackAlloc_ok_iff ..).mp digest
  have outNat : out.toNat = d.toNat - 32 := by
    rw [outLoc,sf,se,sc,sb,aStep,alignment]
    change (d - 32).toNat = _
    rw [u64_sub_toNat_noWrap (by omega),len]
  rw [digestFrame (by omega) (by omega) (by omega) hashed hi,gStep]
  change f.mem x = _
  rw [ff,fe,fc,fb,aStep,same]

end Foundra.AuraScoreMarket
