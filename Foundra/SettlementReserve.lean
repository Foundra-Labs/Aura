import Foundra.HeadToHead
import LeanSVM.CPI

set_option warningAsError true

open LeanSVM

namespace Foundra.SettlementReserve

@[inline] def pay (record recipient : AccountView) (amount : UInt64) : SolanaM Unit := do
  let fromBalance ← AccountView.lamports record
  let toBalance ← AccountView.lamports recipient
  let remaining ← checkedSub64 fromBalance amount Err.insufficientFunds
  let received ← checkedAdd64 toBalance amount
  AccountView.setLamports record remaining
  AccountView.setLamports recipient received

@[inline] def fundOffer (record maker evidence system : AccountView) (ix : ByteSlice) :
    SolanaM Unit := do
  AccountView.requireWritable maker
  AccountView.requireNonDup system
  CPI.checkSystemProg system
  HeadToHead.openChallenge record maker evidence ix
  let fee ← AccountView.readDataU64 record HeadToHead.feeOffset
  SolanaM.require (fee > 0) Err.invalidArgument
  CPI.systemTransfer system maker record fee

@[inline] def settleAndPay (record relayer evidence : AccountView) (ix : ByteSlice) : SolanaM Unit := do
  AccountView.requireWritable relayer
  HeadToHead.settleChallenge record relayer evidence ix
  let credit ← AccountView.readDataU64 record HeadToHead.oracleCreditOffset
  pay record relayer credit

@[inline] def voidAndRefund (record maker : AccountView) (ix : ByteSlice) : SolanaM Unit := do
  SolanaM.require (ix.len == 8) Err.invalidInstructionData
  let op ← loadU64 ix.ptr 0
  SolanaM.require (op == 4) Err.invalidInstructionData
  AccountView.requireWritable maker
  requireKeyEq (AccountView.keyPtr maker) (AccountView.dataPtr record + HeadToHead.makerOffset) Err.invalidArgument
  HeadToHead.voidChallenge record
  let fee ← AccountView.readDataU64 record HeadToHead.feeOffset
  pay record maker fee

def entrypoint (input : Ptr) : SolanaM Unit := do
  let count ← Input.numAccounts input
  if count == 4 then
    let (record, maker, evidence, system, ix, program) ← Input.parse4 input
    ForecastMarket.requireOwnedAccount record program HeadToHead.recordSize
    AccountView.requireWritable record
    AccountView.requireNonDup maker
    SolanaM.require (ix.len == 144) Err.invalidInstructionData
    let op ← loadU64 ix.ptr 0
    SolanaM.require (op == 1) Err.invalidInstructionData
    fundOffer record maker evidence system ix
  else if count == 3 then
    let (record, party, evidence, ix, program) ← Input.parse3 input
    ForecastMarket.requireOwnedAccount record program HeadToHead.recordSize
    AccountView.requireWritable record
    AccountView.requireNonDup party
    SolanaM.require (ix.len >= 8) Err.invalidInstructionData
    let op ← loadU64 ix.ptr 0
    if op == 2 then HeadToHead.acceptChallenge record party evidence ix
    else if op == 3 then settleAndPay record party evidence ix
    else SolanaM.fail Err.invalidInstructionData
  else
    SolanaM.require (count == 2) Err.invalidArgument
    let (record, maker, ix, program) ← Input.parse2 input
    ForecastMarket.requireOwnedAccount record program HeadToHead.recordSize
    AccountView.requireWritable record
    AccountView.requireNonDup maker
    voidAndRefund record maker ix

end Foundra.SettlementReserve
