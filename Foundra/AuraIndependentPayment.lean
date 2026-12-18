import Foundra.AuraIndependentMarket
import LeanSVM.Verify.Specs

set_option warningAsError true
open LeanSVM LeanSVM.Verify

namespace Foundra.AuraIndependentMarket.Payment

/-- Aligned V5 input containing exactly the escrow and one beneficiary. -/
abbrev record : AccountView := 0x400000008
abbrev wallet : AccountView := record + ((recordSize + ABI.accStrideRoundAdd) &&& ABI.align8Mask)
abbrev balance (a : AccountView) := a + ABI.accLamportsOffset
abbrev field (off : UInt64) := record + (ABI.accDataOffset + off)

def Markers (mine other : UInt64) : Prop :=
  (mine = yesReleasedOffset ∧ other = noReleasedOffset) ∨
  (mine = noReleasedOffset ∧ other = yesReleasedOffset)

/-- The payment changes two balances and consumes exactly one entitlement.
    The status, slot, stakes, reserve and other entitlement are unchanged. -/
structure Paid (s post : SvmState) (mine other amount : UInt64) : Prop where
  credit : (post.readU64 (balance wallet)).toNat = (s.readU64 (balance wallet)).toNat + amount.toNat
  debit : (post.readU64 (balance record)).toNat + amount.toNat = (s.readU64 (balance record)).toNat
  marked : post.readU64 (field mine) = 1
  untouched : post.readU64 (field other) = s.readU64 (field other)
  status : post.readU64 (field 0) = s.readU64 (field 0)
  slot : post.readU64 (field DirectRange.finalSlotOffset) = s.readU64 (field DirectRange.finalSlotOffset)
  reserve : post.readU64 (field reserveOffset) = s.readU64 (field reserveOffset)
  yesStake : post.readU64 (field DirectRange.yesStakeOffset) = s.readU64 (field DirectRange.yesStakeOffset)
  frame : ∀ x, ¬inSpan (field mine) 8 x → ¬inSpan (balance wallet) 8 x →
    ¬inSpan (balance record) 8 x → post.mem x = s.mem x
  noStake : post.readU64 (field DirectRange.noStakeOffset) = s.readU64 (field DirectRange.noStakeOffset)

variable {s post : SvmState} {mine other amount : UInt64}

/-- No condition on the counterparty account or signature is needed. -/
theorem payExact (markers : Markers mine other) (fresh : s.readU64 (field mine) = 0)
    (funded : amount.toNat ≤ (s.readU64 (balance record)).toNat)
    (room : (s.readU64 (balance wallet)).toNat + amount.toNat < 2^64) :
    ∃ post, payOnce record wallet mine amount s = .ok () post ∧ Paid s post mine other amount := by
  have transfer : SettlementReserve.pay record wallet amount s = .ok ()
      ((s.writeU64 (balance record) (s.readU64 (balance record) - amount)).writeU64
        (balance wallet) (s.readU64 (balance wallet) + amount)) := by
    simp only [SettlementReserve.pay, AccountView.lamports, AccountView.setLamports,
      bind, SolanaM.bind, rawLoadU64, rawStoreU64,
      checkedSub64_succeeds _ _ _ _ funded, checkedAdd64_succeeds _ _ _ room]
  unfold field at fresh
  simp only [payOnce, AccountView.readDataU64, rawLoadU64, bind, SolanaM.bind, fresh,
    SolanaM.require, beq_self_eq_true, ↓reduceIte, SolanaM.pure, transfer,
    AccountView.writeDataU64, rawStoreU64]
  refine ⟨_, rfl, ?_⟩
  rcases markers with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> constructor
  all_goals
    repeat first
      | rw [readU64_writeU64_same']
      | rw [readU64_writeU64_disjoint_span _ _ _ _ (by decide) (by decide)
          (by unfold spansDisjoint; decide)]
  all_goals first
    | exact u64_add_toNat_noWrap room
    | rw [u64_sub_toNat_noWrap funded]; omega
    | intro x hm hw hr
      rw [mem_writeU64_outside_span _ _ x _ (by decide) hm,
        mem_writeU64_outside_span _ _ x _ (by decide) hw,
        mem_writeU64_outside_span _ _ x _ (by decide) hr]

/-- Even a different payee or amount cannot reuse a consumed side. -/
theorem Paid.noSecondPayment (paid : Paid s post mine other amount) (recipient : AccountView)
    (newAmount : UInt64) :
    payOnce record recipient mine newAmount post = .err Err.invalidAccountData post := by
  have used := paid.marked
  unfold field at used
  simp [payOnce, AccountView.readDataU64, rawLoadU64, bind, SolanaM.bind, used,
    SolanaM.require, SolanaM.fail]

/-- A previously empty zero-data wallet receives enough to recreate the
    account if the payment includes at least the applicable rent floor. -/
theorem emptyWallet (markers : Markers mine other) (fresh : s.readU64 (field mine) = 0)
    (funded : amount.toNat ≤ (s.readU64 (balance record)).toNat)
    (empty : s.readU64 (balance wallet) = 0)
    {minimum : Nat} (covered : minimum ≤ amount.toNat) :
    ∃ post, payOnce record wallet mine amount s = .ok () post ∧
      Paid s post mine other amount ∧ minimum ≤ (post.readU64 (balance wallet)).toNat := by
  obtain ⟨post,ok,paid⟩ := payExact markers fresh funded (by
    rw [empty,UInt64.toNat_zero,Nat.zero_add]; exact UInt64.toNat_lt _)
  exact ⟨post,ok,paid,by rw [paid.credit,empty,UInt64.toNat_zero,Nat.zero_add]; exact covered⟩

variable {program : Ptr} {side : UInt64}

/-- The read-only guards of the two-account release. The beneficiary need
    only be writable. No signature, positive balance or second payee appears. -/
structure Eligible (s : SvmState) (program : Ptr) (side : UInt64) : Prop where
  owned : PublicMarket.writableOwned record program recordSize s = .ok () s
  version : s.readU64 (field AuraProofMarket.versionOffset) = schemaVersion
  valid : side < 2
  decided : DirectRange.paidYes ≤ s.readU64 (field 0)
  bound : s.readU64 (field 0) ≤ AuraChallengeMarket.refundedDispute
  distinct : s.mem wallet = ABI.nonDupMarker
  writable : s.readU8 (wallet + ABI.accIsWritableOffset) ≠ 0
  recipient : readPubkey s (AccountView.keyPtr wallet) =
    readPubkey s (AccountView.dataPtr record + recipientOffset side)
  fresh : s.readU64 (field (releasedOffset side)) = 0

theorem releaseFunded (ready : Eligible s program side)
    (priced : payment (s.readU64 (field 0)) side (s.readU64 (field DirectRange.yesStakeOffset))
      (s.readU64 (field DirectRange.noStakeOffset)) (s.readU64 (field reserveOffset)) s = .ok amount s)
    (funded : amount.toNat ≤ (s.readU64 (balance record)).toNat)
    (room : (s.readU64 (balance wallet)).toNat + amount.toNat < 2^64) :
    ∃ post, release record wallet program side s = .ok () post ∧
      Paid s post (releasedOffset side) (releasedOffset (1-side)) amount := by
  have markers : Markers (releasedOffset side) (releasedOffset (1-side)) := by
    have valid : side.toNat < 2 := UInt64.lt_iff_toNat_lt.mp ready.valid
    have h : side = 0 ∨ side = 1 := by
      simp only [← UInt64.toNat_inj, UInt64.toNat_zero, UInt64.toNat_one]; omega
    rcases h with rfl|rfl
    · exact .inl ⟨rfl,rfl⟩
    · exact .inr ⟨rfl,rfl⟩
  obtain ⟨post, transfer, paid⟩ := payExact markers ready.fresh funded room
  refine ⟨post, ?_, paid⟩
  have nondup : AccountView.requireNonDup wallet Err.invalidAccountData s = .ok () s :=
    (requireNonDup_ok_iff ..).mpr ⟨ready.distinct,rfl⟩
  have write : AccountView.requireWritable wallet Err.invalidAccountData s = .ok () s :=
    (requireWritable_ok_iff ..).mpr ⟨ready.writable,rfl⟩
  have addr := (requireKeyEq_ok_iff _ _ Err.invalidArgument s s).mpr ⟨ready.recipient,rfl⟩
  have version := ready.version
  have lower := ready.decided
  have upper := ready.bound
  unfold field at version lower upper priced
  simp only [release, bind, SolanaM.bind, ready.owned, requireVersion,
    AccountView.readDataU64, rawLoadU64, version, SolanaM.require, beq_self_eq_true,
    SolanaM.pure, decide_eq_true_eq, ready.valid, lower, upper, Bool.and_eq_true,
    and_self, ↓reduceIte, nondup, write, addr, priced, transfer]

/-- Every successful release uses a valid side, the committed recipient,
    and an unconsumed marker. A substituted key cannot receive the funds. -/
theorem releaseBound (ok : release record wallet program side s = .ok () post) :
    side < 2 ∧ readPubkey s (AccountView.keyPtr wallet) =
      readPubkey s (AccountView.dataPtr record + recipientOffset side) ∧
    s.readU64 (field (releasedOffset side)) = 0 := by
  obtain ⟨_,u,owned,tail⟩ := (bind_ok_iff ..).mp ok
  have same : u = s := by
    obtain ⟨_, v, checked, hw⟩ := (bind_ok_iff ..).mp owned
    obtain ⟨_, w, nondup, checked⟩ := (bind_ok_iff ..).mp checked
    obtain ⟨_, x, key, checked⟩ := (bind_ok_iff ..).mp checked
    obtain ⟨_, z, len, size⟩ := (bind_ok_iff ..).mp checked
    exact ((requireWritable_ok_iff ..).mp hw).2.trans (((require_ok_iff ..).mp size).2.trans
      (((rawLoadU64_ok_iff ..).mp len).2.trans (((requireKeyEq_ok_iff ..).mp key).2.trans
        ((requireNonDup_ok_iff ..).mp nondup).2)))
  subst u
  have nd (a : AccountView) (x y : SvmState) (u : Unit) :
      AccountView.requireNonDup a Err.invalidAccountData x = .ok u y → y = x := by
    cases u
    exact fun h => ((requireNonDup_ok_iff ..).mp h).2
  have wr (a : AccountView) (x y : SvmState) (u : Unit) :
      AccountView.requireWritable a Err.invalidAccountData x = .ok u y → y = x := by
    cases u
    exact fun h => ((requireWritable_ok_iff ..).mp h).2
  have key (p q : Ptr) (x y : SvmState) (u : Unit) :
      requireKeyEq p q Err.invalidArgument x = .ok u y → readPubkey x p = readPubkey x q ∧ y = x := by
    cases u
    exact (requireKeyEq_ok_iff ..).mp
  simp only [requireVersion, payment, payOnce, bind_ok_iff, AccountView.readDataU64, rawLoadU64_ok_iff,
    checkedAdd64_ok_iff, require_ok_iff, beq_iff_eq, decide_eq_true_eq] at tail
  unfold field
  grind

theorem Paid.noSecondRelease (paid : Paid s post (releasedOffset side) other amount)
    (next : SvmState) (target : Ptr) :
    release record wallet target side post ≠ .ok () next := by
  intro ok
  have impossible := (releaseBound ok).2.2
  rw [paid.marked] at impossible
  contradiction

end Foundra.AuraIndependentMarket.Payment
