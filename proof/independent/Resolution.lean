import Construct
import Delivery
import Errors
import ReviewWrites

/-! Construct both settlement calls from the single live disputed market.
    No decision, release success or subsequent input buffer is a premise. -/
set_option warningAsError true
open LeanSVM LeanSVM.Verify
namespace Foundra.AuraIndependentMarket
namespace Payment
open AuraChallengeMarket (ReviewQuorum NoReviewQuorum refundedDispute)
variable {s : SvmState} {rent : Svm.RentSysvar} {first : UInt64}

/-- Initial requirements at the resolution deadline. The evidence trace
    establishes the tag domain without assuming the final vote pattern. -/
structure Pending (s : SvmState) (rent : Svm.RentSysvar) : Prop where
  command : Seal.Command s
  live : requireLive record s = .ok () s
  version : s.readU64 (field AuraProofMarket.versionOffset) = schemaVersion
  stack : s.stackSp = 0x200001000
  reported : s.readU64 (Seal.data + DirectRange.resolveByOffset) ≤ s.slot
  disputed : AuraChallengeMarket.Disputed Seal.data s
  ready : s.readU64 (Seal.data + AuraChallengeMarket.resolveByOffset) ≤ s.slot
  history : EvidenceHistory s
  yes : s.readU64 (field yesReleasedOffset) = 0
  no : s.readU64 (field noReleasedOffset) = 0
  covered : Svm.rentExemptMinimum rent 0 ≤ (s.readU64 (field reserveOffset)).toNat
  available : Svm.rentExemptMinimum rent recordSize.toNat +
    (s.readU64 (field DirectRange.yesStakeOffset)).toNat +
    (s.readU64 (field DirectRange.noStakeOffset)).toNat +
    2 * (s.readU64 (field reserveOffset)).toNat ≤ (s.readU64 (balance record)).toNat

theorem Pending.dispute (h : Pending s rent) : Dispute s rent :=
  ⟨h.command.count,h.command.full,h.command.size,h.command.len,h.command.op,h.command.owned,
   h.live,h.version,h.stack,h.reported,h.disputed,h.ready,h.history.valid,
   h.yes,h.no,h.covered,h.available⟩

/-- A unique matching verdict AND digest, or the disputed refund.
    There is no third way for a live, well-formed dispute to settle. -/
theorem decisionPartition (h : Pending s rent) :
    (outcome s = refundedDispute ↔ NoReviewQuorum Seal.data s) ∧
    (outcome s ≠ refundedDispute →
      ∃ digest, ReviewTag (outcome s) ∧ ReviewQuorum Seal.data s (outcome s) digest ∧
        ∀ v d, ReviewQuorum Seal.data s v d → v = outcome s ∧ d = digest) := by
  constructor
  · refine ⟨?_,outcomeRefund⟩
    intro eq
    rcases (outcomeExact h.history.valid _).mp eq with ⟨missing,_⟩ | ⟨tag,_⟩
    · exact missing
    · rcases tag with y | n | z <;> contradiction
  · intro matched
    obtain ⟨_,ok,closed,_⟩ := h.dispute.finalize
    obtain ⟨digest,pair,unique⟩ := Seal.uniqueReview h.command h.live h.stack h.disputed ok
      (by rwa [closed.result])
    rw [closed.result] at pair unique
    exact ⟨digest,h.history.valid.quorum pair,pair,unique⟩

/-- The main constructive result. Both serialized wallet inputs are derived
    from previous outputs without access to either bettor's signature. -/
theorem resolveDispute (h : Pending s rent) (v : first < 2) :
    ∃ t c e, entrypoint Seal.input s = .ok () t ∧
      Seal.Sealed s t (outcome s) ∧
      entrypoint Seal.input (repackInput t first) = .ok () c ∧
      RentOK rent (repackInput t first) c ∧
      (c.readU64 (balance wallet)).toNat = award s (outcome s) first ∧
      entrypoint Seal.input (repackInput c (1-first)) = .ok () e ∧
      RentOK rent (repackInput c (1-first)) e ∧
      (e.readU64 (balance wallet)).toNat = award s (outcome s) (1-first) ∧
      e.readU64 (field (releasedOffset first)) = 1 ∧
      e.readU64 (field (releasedOffset (1-first))) = 1 ∧
      e.readU64 (field 0) = outcome s ∧
      Svm.rentExemptMinimum rent recordSize.toNat ≤ (e.readU64 (balance record)).toNat ∧
      (e.readU64 (balance record)).toNat + award s (outcome s) first + award s (outcome s) (1-first) =
        (s.readU64 (balance record)).toNat := by
  obtain ⟨t,ok,done,one⟩ := disputedBothOrders h.dispute v
  obtain ⟨c,ok1,rent1,paid1,two⟩ := one _ (repack t first)
  obtain ⟨e,rest⟩ := two _ (repack c (1-first))
  exact ⟨t,c,e,ok,done,ok1,rent1,paid1,rest⟩

end Payment
namespace Ledger
open Svm (SlotBank Txn TxnOutcome)
open Payment

/-- Conditional bridge to actual modeled commit. Transaction admission and
    agreement of the runtime balance fields with the source output are explicit.
    Neither an expected payout nor the final bank balances are premises. -/
theorem releaseThroughCommit {s : SvmState} {i status : UInt64} {rent : Svm.RentSysvar}
    (wire : Wire s i) (h : Eligible s programAddr i) (funds : FundedResult s rent status)
    (room : (s.readU64 (balance wallet)).toNat + award s status i < 2^64) :
    ∃ t, entrypoint Seal.input s = .ok () t ∧ rentPass rent s t ∧
      ∀ (b next : SlotBank) (tx : Txn) (o : TxnOutcome) (market recipient other : Svm.Pubkey),
        b.commit tx o = .ok next → o.stage = .executed → o.error = none → o.keys.toList.Nodup →
        (b.get market).lamports = (s.readU64 (balance record)).toNat →
        (b.get recipient).lamports = (s.readU64 (balance wallet)).toNat →
        OutputAt o market t record → OutputAt o recipient t wallet →
        (∀ j : Nat, o.keys[j]? ≠ some other) →
        (next.get recipient).lamports = (b.get recipient).lamports + award s status i ∧
        (next.get market).lamports + award s status i = (b.get market).lamports ∧
        next.account other = b.account other := by
  obtain ⟨t,amt,ok,p,price,_,_,_,_,_,allowed⟩ := anyStartingBalance wire h funds room
  refine ⟨t,ok,allowed,?_⟩
  intro b next tx o market recipient other commit stage success unique oldM oldR m r absent
  have result := committedPayment p price commit stage success unique oldM oldR m r absent
  have eq : gross s i = award s status i := by rw [gross,funds.result,award]
  rwa [eq] at result

end Ledger
end Foundra.AuraIndependentMarket
