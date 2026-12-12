import Foundra.DirectRange

set_option warningAsError true

open LeanSVM

namespace Foundra.AuraProofMarket

abbrev recordSize : UInt64 := 432
abbrev schemaVersion : UInt64 := 3
abbrev termsOffset : UInt64 := 120
abbrev rosterOffset : UInt64 := 184
abbrev versionOffset : UInt64 := 280
abbrev votesOffset : UInt64 := 288
abbrev voteSize : UInt64 := 48
abbrev openTermsSize : UInt64 := 208
abbrev pdaTag : UInt32 := 0x33525541 -- AUR3
abbrev pdaBump : UInt8 := 255

/-- Two matching immutable reports form a quorum for this outcome and evidence. -/
def HasQuorum {α : Type} (a b c : Option α) (report : α) : Prop :=
  (a = some report ∧ b = some report) ∨ (a = some report ∧ c = some report) ∨
    (b = some report ∧ c = some report)

theorem conflictingQuorumsImpossible {α : Type} {a b c : Option α} {first second : α}
    (left : HasQuorum a b c first) (right : HasQuorum a b c second) : first = second := by
  rcases left with h | h | h <;> rcases right with k | k | k <;> simp_all

@[inline] def requireBothWallets (yesWallet noWallet : AccountView) : SolanaM Unit := do
  AccountView.requireSigner yesWallet
  AccountView.requireSigner noWallet

theorem missingYesSignaturePreservesState (yesWallet noWallet : AccountView) (state : SvmState)
    (unsigned : state.readU8 (yesWallet + ABI.accIsSignerOffset) = 0) :
    SolanaM.runEntry (requireBothWallets yesWallet noWallet) state = (Err.missingRequiredSignature, state) := by
  simp [requireBothWallets, AccountView.requireSigner, AccountView.isSigner, rawLoadU8,
    Bind.bind, SolanaM.bind, Pure.pure, SolanaM.require, SolanaM.pure, SolanaM.fail, SolanaM.runEntry, unsigned]

theorem missingNoSignaturePreservesState (yesWallet noWallet : AccountView) (state : SvmState)
    (signed : state.readU8 (yesWallet + ABI.accIsSignerOffset) ≠ 0)
    (unsigned : state.readU8 (noWallet + ABI.accIsSignerOffset) = 0) :
    SolanaM.runEntry (requireBothWallets yesWallet noWallet) state = (Err.missingRequiredSignature, state) := by
  simp [requireBothWallets, AccountView.requireSigner, AccountView.isSigner, rawLoadU8,
    Bind.bind, SolanaM.bind, Pure.pure, SolanaM.require, SolanaM.pure, SolanaM.fail, SolanaM.runEntry, signed, unsigned]

@[noinline] def openingSeed (ix yesKey noKey out : Ptr) : SolanaM Unit := do
  let descriptors ← stackAlloc 48
  storeU64 descriptors 0 ix
  storeU64 descriptors 8 openTermsSize
  storeU64 descriptors 16 yesKey
  storeU64 descriptors 24 32
  storeU64 descriptors 32 noKey
  storeU64 descriptors 40 32
  let result ← sha256 descriptors 3 out
  SolanaM.require (result == 0) Err.invalidArgument

@[noinline] def requireRentDeposit (deposit : UInt64) : SolanaM Unit := do
  let rent ← stackAlloc 24
  let result ← getRent rent
  SolanaM.require (result == 0) Err.invalidArgument
  let rate ← loadU64 rent 0
  let threshold ← loadU64 rent 8
  -- Solana's two supported rent profiles encode 1.0 or 2.0 as an f64.
  let multiplier : UInt64 := if threshold == 0x3ff0000000000000 then 1
    else if threshold == 0x4000000000000000 then 2 else 0
  SolanaM.require (multiplier != 0 && rate > 0) Err.invalidAccountData
  let storage ← checkedMul64 (recordSize + 128) rate
  let minimum ← checkedMul64 storage multiplier
  SolanaM.require (deposit == minimum) Err.accountNotRentExempt

@[noinline] def createMarket (record payer system : AccountView) (program seed : Ptr)
    (deposit : UInt64) : SolanaM Unit := do
  AccountView.requireNonDup record
  AccountView.requireWritable record
  requireKeyEq (AccountView.ownerPtr record) (AccountView.keyPtr system) Err.illegalOwner
  let size ← AccountView.dataLen record
  SolanaM.require (size == 0) Err.accountAlreadyInitialized
  requireRentDeposit deposit
  let present ← AccountView.lamports record
  if present < deposit then
    CPI.systemTransfer system payer record (deposit - present)
  CPI.systemAllocateSigned system record recordSize pdaTag seed pdaBump
  CPI.systemAssignSigned system record program pdaTag seed pdaBump

@[noinline] def checkPublisher (publisher yesKey noKey : Ptr) : SolanaM Unit := do
  ForecastMarket.requireDigest publisher
  requireKeyNe publisher yesKey Err.invalidInstructionData
  requireKeyNe publisher noKey Err.invalidInstructionData

@[noinline] def openMarket (record yesWallet noWallet system : AccountView) (ix : LeanSVM.ByteSlice)
    (program : Ptr) : SolanaM Unit := do
  AccountView.requireNonDup yesWallet
  AccountView.requireNonDup noWallet
  AccountView.requireWritable yesWallet
  AccountView.requireWritable noWallet
  requireBothWallets yesWallet noWallet
  AccountView.requireNonDup system
  CPI.checkSystemProg system
  let acceptBy ← loadU64 ix.ptr 8
  let cutoff ← loadU64 ix.ptr 16
  let reportBy ← loadU64 ix.ptr 24
  let yesStake ← loadU64 ix.ptr 32
  let noStake ← loadU64 ix.ptr 40
  let now ← getClockSlot
  SolanaM.require (now < acceptBy && acceptBy <= cutoff && cutoff < reportBy) PositionTrading.outsideTradingWindow
  SolanaM.require (yesStake > 0 && noStake > 0) Err.invalidArgument
  let _ ← checkedAdd64 yesStake noStake
  ForecastMarket.requireDigest (ix.ptr + 48)
  ForecastMarket.requireDigest (ix.ptr + 80)
  let yesKey := AccountView.keyPtr yesWallet
  let noKey := AccountView.keyPtr noWallet
  let first := ix.ptr + 112
  let second := ix.ptr + 144
  let third := ix.ptr + 176
  checkPublisher first yesKey noKey
  checkPublisher second yesKey noKey
  checkPublisher third yesKey noKey
  requireKeyNe first second Err.invalidInstructionData
  requireKeyNe first third Err.invalidInstructionData
  requireKeyNe second third Err.invalidInstructionData
  let seed ← stackAlloc 32
  openingSeed ix.ptr yesKey noKey seed
  let deposit ← loadU64 ix.ptr openTermsSize
  createMarket record yesWallet system program seed deposit
  CPI.systemTransfer system yesWallet record yesStake
  CPI.systemTransfer system noWallet record noStake
  let data := AccountView.dataPtr record
  memcpy (data + DirectRange.acceptByOffset) (ix.ptr + 8) 40
  pubkeyCopy (data + DirectRange.yesWalletOffset) yesKey
  pubkeyCopy (data + DirectRange.noWalletOffset) noKey
  memcpy (data + termsOffset) (ix.ptr + 48) 160
  AccountView.writeDataU64 record versionOffset schemaVersion
  AccountView.writeDataU64 record 0 DirectRange.live

@[inline] def requireLive (record : AccountView) : SolanaM Unit := do
  let version ← AccountView.readDataU64 record versionOffset
  SolanaM.require (version == schemaVersion) Err.invalidAccountData
  PublicMarket.requireStatus record DirectRange.live

@[inline] def requireReport (state : UInt64) : SolanaM Unit :=
  SolanaM.require (state == 0) Err.accountAlreadyInitialized

theorem publisherCannotReplaceReport (stored : UInt64) (state : SvmState) (cast : stored ≠ 0) :
    SolanaM.runEntry (requireReport stored) state = (Err.accountAlreadyInitialized, state) := by
  simp [requireReport, SolanaM.runEntry, SolanaM.require, SolanaM.fail, cast]

@[inline] def requireReportWindow (now cutoff reportBy : UInt64) : SolanaM Unit :=
  SolanaM.require (cutoff <= now && now < reportBy) PositionTrading.outsideTradingWindow

theorem reportsCloseAtDeadline (now cutoff reportBy : UInt64) (state : SvmState)
    (late : reportBy ≤ now) :
    SolanaM.runEntry (requireReportWindow now cutoff reportBy) state =
      (PositionTrading.outsideTradingWindow, state) := by
  have closed : ¬now < reportBy := UInt64.not_lt.mpr late
  simp [requireReportWindow, SolanaM.runEntry, SolanaM.require, SolanaM.fail, closed]

/-- The report handler accepts the cutoff slot and excludes the report deadline. -/
theorem reportWindowMatchesDeadlines (now cutoff reportBy : UInt64) (state : SvmState) :
    requireReportWindow now cutoff reportBy state =
      if cutoff ≤ now ∧ now < reportBy then .ok () state
      else .err PositionTrading.outsideTradingWindow state := by
  simp only [requireReportWindow, SolanaM.require, Bool.and_eq_true, decide_eq_true_eq]
  split <;> rfl

@[noinline] def report (record publisher : AccountView) (ix : LeanSVM.ByteSlice) (program : Ptr) : SolanaM Unit := do
  PublicMarket.writableOwned record program recordSize
  requireLive record
  AccountView.requireNonDup publisher
  AccountView.requireSigner publisher
  let index ← loadU64 ix.ptr 8
  SolanaM.require (index < 3) Err.invalidInstructionData
  let verdict ← loadU64 ix.ptr 16
  SolanaM.require (verdict == DirectRange.paidYes || verdict == DirectRange.paidNo ||
    verdict == DirectRange.refundedInconclusive) Err.invalidInstructionData
  let data := AccountView.dataPtr record
  requireKeyEq (AccountView.keyPtr publisher) (data + rosterOffset + index * 32) Err.invalidInstructionData
  requireKeyEq (ix.ptr + 24) (data + termsOffset) Err.invalidInstructionData
  ForecastMarket.requireDigest (ix.ptr + 56)
  let now ← getClockSlot
  let cutoff ← AccountView.readDataU64 record DirectRange.cutoffOffset
  let reportBy ← AccountView.readDataU64 record DirectRange.resolveByOffset
  requireReportWindow now cutoff reportBy
  let vote := data + votesOffset + index * voteSize
  let stored ← loadU64 vote 0
  requireReport stored
  storeU64 vote 0 verdict
  storeU64 vote 8 now
  pubkeyCopy (vote + 16) (ix.ptr + 56)

@[noinline] def matchingVerdict (first second : Ptr) : SolanaM UInt64 := do
  let firstVerdict ← loadU64 first 0
  let secondVerdict ← loadU64 second 0
  if firstVerdict == 0 || firstVerdict != secondVerdict then return 0
  let equalDigest ← pubkeyEq (first + 16) (second + 16)
  return if equalDigest then firstVerdict else 0

/-- A pair counts only if both reports carry the same nonempty verdict and exact evidence digest. -/
theorem matchingVerdictReadsExactPair (first second : Ptr) (state : SvmState) :
    matchingVerdict first second state = .ok
      (if state.readU64 first ≠ 0 ∧ state.readU64 first = state.readU64 second ∧
        Verify.readPubkey state (first + 16) = Verify.readPubkey state (second + 16)
        then state.readU64 first else 0) state := by
  have digestRead : pubkeyEq (first + 16) (second + 16) state =
      .ok (decide (Verify.readPubkey state (first + 16) = Verify.readPubkey state (second + 16))) state :=
    (Verify.pubkeyEq_ok_iff _ _ _ _ _).mpr ⟨rfl, rfl⟩
  simp only [matchingVerdict, loadU64, UInt64.add_zero, rawLoadU64, Bind.bind, SolanaM.bind,
    Pure.pure, Bool.or_eq_true, beq_iff_eq, bne_iff_ne]
  by_cases skip : state.readU64 first = 0 ∨ state.readU64 first ≠ state.readU64 second
  · rw [ite_eq_left skip]
    rcases skip with empty | different
    · simp [empty, SolanaM.pure]
    · simp [different, SolanaM.pure]
  · rw [ite_eq_right skip]
    have nonzero : state.readU64 first ≠ 0 := fun empty => skip (.inl empty)
    have equal : state.readU64 first = state.readU64 second := Decidable.not_not.mp (fun ne => skip (.inr ne))
    have nonzeroSecond : state.readU64 second ≠ 0 := equal ▸ nonzero
    simp [SolanaM.bind, SolanaM.pure, digestRead, equal, nonzeroSecond]

@[noinline] def acceptedVerdict (votes : Ptr) : SolanaM UInt64 := do
  let second := votes + voteSize
  let third := second + voteSize
  let firstPair ← matchingVerdict votes second
  if firstPair != 0 then return firstPair
  let secondPair ← matchingVerdict votes third
  if secondPair != 0 then return secondPair
  matchingVerdict second third

/-- Read a report's verdict and all 32 evidence bytes. An empty report has verdict zero. -/
def reportAt (state : SvmState) (vote : Ptr) : Option (UInt64 × Verify.Pubkey) :=
  let verdict := state.readU64 vote
  if verdict = 0 then none else some (verdict, Verify.readPubkey state (vote + 16))

private def pairVerdict : Option (UInt64 × Verify.Pubkey) → Option (UInt64 × Verify.Pubkey) → UInt64
  | some a, some b => if a = b then a.1 else 0
  | _, _ => 0

private theorem matchingVerdictReadsReports (first second : Ptr) (state : SvmState) :
    matchingVerdict first second state = .ok (pairVerdict (reportAt state first) (reportAt state second)) state := by
  rw [matchingVerdictReadsExactPair]
  by_cases firstEmpty : state.readU64 first = 0
  · simp [pairVerdict, reportAt, firstEmpty]
  · by_cases secondEmpty : state.readU64 second = 0
    · simp [pairVerdict, reportAt, firstEmpty, secondEmpty]
    · simp [pairVerdict, reportAt, firstEmpty, secondEmpty]

private theorem pairVerdictMatches {a b : Option (UInt64 × Verify.Pubkey)} {verdict : UInt64}
    (nonzero : verdict ≠ 0) :
    pairVerdict a b = verdict ↔ ∃ digest, a = some (verdict, digest) ∧ b = some (verdict, digest) := by
  cases a with
  | none => simp [pairVerdict, Ne.symm nonzero]
  | some first =>
    cases b with
    | none => simp [pairVerdict, Ne.symm nonzero]
    | some second =>
      by_cases equal : first = second
      · subst second
        rcases first with ⟨result, digest⟩
        simp [pairVerdict]
      · simp only [pairVerdict, ite_eq_right equal, Ne.symm nonzero, false_iff]
        rintro ⟨digest, firstEqual, secondEqual⟩
        exact equal ((Option.some.inj firstEqual).trans (Option.some.inj secondEqual).symm)

private theorem chooseQuorumVerdict (a b c : Option (UInt64 × Verify.Pubkey)) (verdict : UInt64)
    (nonzero : verdict ≠ 0) :
    (if pairVerdict a b ≠ 0 then pairVerdict a b
      else if pairVerdict a c ≠ 0 then pairVerdict a c else pairVerdict b c) = verdict ↔
      ∃ digest, HasQuorum a b c (verdict, digest) := by
  have keepVerdict {actual : UInt64} (quorum : ∃ digest, HasQuorum a b c (actual, digest))
      (expected : ∃ digest, HasQuorum a b c (verdict, digest)) : actual = verdict := by
    obtain ⟨_, actualQuorum⟩ := quorum
    obtain ⟨_, expectedQuorum⟩ := expected
    exact congrArg Prod.fst (conflictingQuorumsImpossible actualQuorum expectedQuorum)
  by_cases firstMatches : pairVerdict a b ≠ 0
  · simp only [ite_eq_left firstMatches]
    constructor
    · intro result
      obtain ⟨digest, pair⟩ := (pairVerdictMatches nonzero).mp result
      exact ⟨digest, .inl pair⟩
    · apply keepVerdict
      obtain ⟨digest, pair⟩ := (pairVerdictMatches firstMatches).mp rfl
      exact ⟨digest, .inl pair⟩
  · by_cases secondMatches : pairVerdict a c ≠ 0
    · simp only [ite_eq_right firstMatches, ite_eq_left secondMatches]
      constructor
      · intro result
        obtain ⟨digest, pair⟩ := (pairVerdictMatches nonzero).mp result
        exact ⟨digest, .inr (.inl pair)⟩
      · apply keepVerdict
        obtain ⟨digest, pair⟩ := (pairVerdictMatches secondMatches).mp rfl
        exact ⟨digest, .inr (.inl pair)⟩
    · simp only [ite_eq_right firstMatches, ite_eq_right secondMatches]
      constructor
      · intro result
        obtain ⟨digest, pair⟩ := (pairVerdictMatches nonzero).mp result
        exact ⟨digest, .inr (.inr pair)⟩
      · rintro ⟨digest, pair | pair | pair⟩
        · exact False.elim (firstMatches (fun zero =>
            nonzero (((pairVerdictMatches nonzero).mpr ⟨digest, pair⟩).symm.trans zero)))
        · exact False.elim (secondMatches (fun zero =>
            nonzero (((pairVerdictMatches nonzero).mpr ⟨digest, pair⟩).symm.trans zero)))
        · exact (pairVerdictMatches nonzero).mpr ⟨digest, pair⟩

/-- A nonzero close verdict is returned exactly when two recorded reports match in full. -/
theorem acceptedVerdictExactlyQuorum (votes : Ptr) (state : SvmState) (verdict : UInt64)
    (nonzero : verdict ≠ 0) :
    acceptedVerdict votes state = .ok verdict state ↔
      ∃ digest, HasQuorum (reportAt state votes) (reportAt state (votes + voteSize))
        (reportAt state (votes + voteSize + voteSize)) (verdict, digest) := by
  rw [← chooseQuorumVerdict _ _ _ verdict nonzero]
  simp only [acceptedVerdict, Bind.bind, SolanaM.bind, matchingVerdictReadsReports, bne_iff_ne]
  split
  · simp [Pure.pure, SolanaM.pure]
  · simp only [SolanaM.bind, matchingVerdictReadsReports]
    split
    · simp [Pure.pure, SolanaM.pure]
    · simp [matchingVerdictReadsReports]

@[noinline] def closeMarket (record yesWallet noWallet : AccountView) (program : Ptr) : SolanaM Unit := do
  PublicMarket.writableOwned record program recordSize
  requireLive record
  DirectRange.requireWallets record yesWallet noWallet
  let now ← getClockSlot
  let reportBy ← AccountView.readDataU64 record DirectRange.resolveByOffset
  SolanaM.require (reportBy <= now) PositionTrading.outsideTradingWindow
  let verdict ← acceptedVerdict (AccountView.dataPtr record + votesOffset)
  let status := if verdict == 0 then DirectRange.refundedExpired else verdict
  let yesStake ← AccountView.readDataU64 record DirectRange.yesStakeOffset
  let noStake ← AccountView.readDataU64 record DirectRange.noStakeOffset
  let pot ← checkedAdd64 yesStake noStake
  let decision := if status == DirectRange.paidYes then IntervalEvidence.yes
    else if status == DirectRange.paidNo then IntervalEvidence.no else IntervalEvidence.inconclusive
  let (_, yesAmount, noAmount) := DirectRange.payoutPlan decision yesStake noStake pot
  DirectRange.finish record yesWallet noWallet status yesAmount noAmount now

/-- Once a market is sealed, both mutating handlers fail before touching the account or funds. -/
theorem sealedMarketRejectsReportsAndClosing (record publisher yesWallet noWallet : AccountView)
    (ix : LeanSVM.ByteSlice) (program : Ptr) (state : SvmState)
    (owned : PublicMarket.writableOwned record program recordSize state = .ok () state)
    (version : state.readU64 (record + (ABI.accDataOffset + versionOffset)) = schemaVersion)
    (sealed : state.readU64 (record + ABI.accDataOffset) ≠ DirectRange.live) :
    SolanaM.runEntry (report record publisher ix program) state = (Err.invalidAccountData, state) ∧
      SolanaM.runEntry (closeMarket record yesWallet noWallet program) state = (Err.invalidAccountData, state) := by
  have guarded : requireLive record state = .err Err.invalidAccountData state := by
    simp [requireLive, PublicMarket.requireStatus, AccountView.readDataU64, rawLoadU64,
      bind, SolanaM.bind, SolanaM.pure, SolanaM.require, SolanaM.fail, version, sealed]
  simp [report, closeMarket, SolanaM.runEntry, bind, SolanaM.bind, owned, guarded]

def entrypoint (input : Ptr) : SolanaM Unit := do
  let count ← Input.numAccounts input
  if count == 4 then
    let (record, yesWallet, noWallet, system, ix, program) ← Input.parse4 input
    SolanaM.require (ix.len == openTermsSize + 8) Err.invalidInstructionData
    let op ← loadU64 ix.ptr 0
    SolanaM.require (op == 1) Err.invalidInstructionData
    openMarket record yesWallet noWallet system ix program
  else if count == 2 then
    let (record, publisher, ix, program) ← Input.parse2 input
    SolanaM.require (ix.len == 88) Err.invalidInstructionData
    let op ← loadU64 ix.ptr 0
    SolanaM.require (op == 2) Err.invalidInstructionData
    report record publisher ix program
  else
    SolanaM.require (count == 3) Err.invalidArgument
    let (record, yesWallet, noWallet, ix, program) ← Input.parse3 input
    SolanaM.require (ix.len == 8) Err.invalidInstructionData
    let op ← loadU64 ix.ptr 0
    SolanaM.require (op == 3) Err.invalidInstructionData
    closeMarket record yesWallet noWallet program

end Foundra.AuraProofMarket
