import Resolution

/-! A concrete witness against vacuous premises. The word table and slot
    are reconstructed by fixture.py from silent.json, recorded before
    finalizing a signed LiteSVM market with no review votes. -/
set_option warningAsError true
set_option maxRecDepth 12000
set_option maxHeartbeats 2000000
open LeanSVM LeanSVM.Verify
namespace Foundra.AuraIndependentMarket.Payment.Example

private def word (offset : UInt64) : UInt64 :=
  if offset == 0 then 0x0000000000000001 else
  if offset == 8 then 0x00000000000100ff else
  if offset == 16 then 0x55c1a3cd65a21b57 else
  if offset == 24 then 0x66686daf76dc869d else
  if offset == 32 then 0x506850104651656c else
  if offset == 40 then 0x1466ced007cc9cb7 else
  if offset == 48 then 0xdc774919da0742d5 else
  if offset == 56 then 0x752ebcc2fedb6af4 else
  if offset == 64 then 0xed4f18428a5a2db5 else
  if offset == 72 then 0xdae8e3f02400c0fd else
  if offset == 80 then 0x00000000006da9c0 else
  if offset == 88 then 0x00000000000003b8 else
  if offset == 96 then 0x0000000000000001 else
  if offset == 104 then 0x0000000000000005 else
  if offset == 112 then 0x000000000000000a else
  if offset == 120 then 0x0000000000000014 else
  if offset == 128 then 0x000000000001d4c0 else
  if offset == 136 then 0x00000000000445c0 else
  if offset == 152 then 0x1d52cba2a1341c51 else
  if offset == 160 then 0x798edeb846b26bf1 else
  if offset == 168 then 0x2ab2767e5c23ce97 else
  if offset == 176 then 0x8add1948a203753d else
  if offset == 184 then 0x27727cd355bede31 else
  if offset == 192 then 0x8760aa1c1337b168 else
  if offset == 200 then 0xd74bb9600b2e0b08 else
  if offset == 208 then 0xbc98a4cf7545d185 else
  if offset == 216 then 0x06d3bb5921075a15 else
  if offset == 224 then 0x6b8f74722c757607 else
  if offset == 232 then 0xfa343b155601e2bd else
  if offset == 240 then 0x9aca03c26fd77749 else
  if offset == 248 then 0x0101010101010101 else
  if offset == 256 then 0x0101010101010101 else
  if offset == 264 then 0x0101010101010101 else
  if offset == 272 then 0x0101010101010101 else
  if offset == 280 then 0xc4d526ff1508c364 else
  if offset == 288 then 0xd68ea37412e1f8af else
  if offset == 296 then 0x03c1a49d045305dd else
  if offset == 304 then 0x0969777a5b57a972 else
  if offset == 312 then 0x9f27e27f7c132a1e else
  if offset == 320 then 0x9c0e0a0344067f9d else
  if offset == 328 then 0xe41ae7dc81f7450b else
  if offset == 336 then 0x54160384430f9c51 else
  if offset == 344 then 0x642e96b8d38c08b4 else
  if offset == 352 then 0x7efc86fb1637aca8 else
  if offset == 360 then 0x2156ebf125d0e17a else
  if offset == 368 then 0x28ccb2113666ab55 else
  if offset == 376 then 0x0000000000000005 else
  if offset == 384 then 0x0000000000000002 else
  if offset == 392 then 0x000000000000000a else
  if offset == 400 then 0x08cfd79a40c57f88 else
  if offset == 408 then 0x70984d217aea32f2 else
  if offset == 416 then 0x3cd90ab2dcba53f5 else
  if offset == 424 then 0x354af775cb0457f8 else
  if offset == 432 then 0x0000000000000002 else
  if offset == 440 then 0x000000000000000a else
  if offset == 448 then 0x08cfd79a40c57f88 else
  if offset == 456 then 0x70984d217aea32f2 else
  if offset == 464 then 0x3cd90ab2dcba53f5 else
  if offset == 472 then 0x354af775cb0457f8 else
  if offset == 528 then 0x000000000000001e else
  if offset == 536 then 0x0000000000000028 else
  if offset == 544 then 0xc887a60ca463dae8 else
  if offset == 552 then 0x6c784ab25ce0fc7c else
  if offset == 560 then 0x57b50dc749cc757e else
  if offset == 568 then 0xaace866a1c6f023f else
  if offset == 576 then 0xcb0c3f74290edbac else
  if offset == 584 then 0xe096cb04a1d08686 else
  if offset == 592 then 0xe7658753c1febe5a else
  if offset == 600 then 0xaa498cdcf7695859 else
  if offset == 608 then 0xe9b39240fe6b0443 else
  if offset == 616 then 0x0dc2dc15daea9449 else
  if offset == 624 then 0x5439fd58b607aa8a else
  if offset == 632 then 0xdea5dc8bfb0e8eeb else
  if offset == 640 then 0x0000000000000004 else
  if offset == 648 then 0x0000000000000014 else
  if offset == 656 then 0xb8dc52061e0a7464 else
  if offset == 664 then 0x9d383c321441c6ca else
  if offset == 672 then 0x3449d0923ebe4fb8 else
  if offset == 680 then 0x9cd6ad4e06b3f636 else
  if offset == 688 then 0x1d52cba2a1341c51 else
  if offset == 696 then 0x798edeb846b26bf1 else
  if offset == 704 then 0x2ab2767e5c23ce97 else
  if offset == 712 then 0x8add1948a203753d else
  if offset == 720 then 0x0000000000000003 else
  if offset == 728 then 0x0000000000000014 else
  if offset == 736 then 0x6d64e133c334367c else
  if offset == 744 then 0x1cb82328a9d5c085 else
  if offset == 752 then 0xf594f307e912b004 else
  if offset == 760 then 0xcfab0a229553dc58 else
  if offset == 768 then 0x27727cd355bede31 else
  if offset == 776 then 0x8760aa1c1337b168 else
  if offset == 784 then 0xd74bb9600b2e0b08 else
  if offset == 792 then 0xbc98a4cf7545d185 else
  if offset == 1024 then 0x000000000009ec00 else
  if offset == 11288 then 0xffffffffffffffff else
  if offset == 11296 then 0x0000000000000008 else
  if offset == 11304 then 0x0000000000000003 else
  if offset == 11312 then 0xdc774919da0742d5 else
  if offset == 11320 then 0x752ebcc2fedb6af4 else
  if offset == 11328 then 0xed4f18428a5a2db5 else
  if offset == 11336 then 0xdae8e3f02400c0fd else
  0

def observed : SvmState := { SvmState.empty with
  slot := 40, mem := fun ptr =>
    let x := ptr - Seal.input
    (word (x &&& 0xfffffffffffffff8) >>> ((x &&& 7) * 8)).toUInt8 }

def schedule : Svm.RentSysvar :=
  { lamportsPerByteYear := 5080, exemptionThresholdBits := 0x3ff0000000000000 }

theorem actualDispute : Pending observed schedule := by
  refine ⟨⟨rfl,rfl,rfl,rfl,rfl,?_⟩,?_,rfl,rfl,?_,?_,?_,.empty rfl rfl rfl,
    rfl,rfl,?_,?_⟩
  · rfl
  · rfl
  · decide
  · apply Or.inl
    decide
  · decide
  · decide
  · decide

theorem silentRefund : outcome observed = AuraChallengeMarket.refundedDispute := by
  rw [(decisionPartition actualDispute).1,AuraChallengeMarket.noReviewQuorumIff]
  rfl

theorem observedSettlement (first : UInt64) (valid : first < 2) :
    ∃ t c e, entrypoint Seal.input observed = .ok () t ∧
      t.readU64 Seal.flag = AuraChallengeMarket.refundedDispute ∧
      entrypoint Seal.input (repackInput t first) = .ok () c ∧
      (c.readU64 (balance wallet)).toNat = (if first == 0 then 770240 else 930240) ∧
      entrypoint Seal.input (repackInput c (1-first)) = .ok () e ∧
      (e.readU64 (balance wallet)).toNat = (if first == 0 then 930240 else 770240) ∧
      (e.readU64 (balance record)).toNat = 5486400 := by
  obtain ⟨t,c,e,ok,d,a,_,x,b,_,y,_,_,_,_,money⟩ := resolveDispute actualDispute valid
  have eq := d.result.trans silentRefund
  rw [silentRefund] at x y money
  have h : first.toNat < 2 := UInt64.lt_iff_toNat_lt.mp valid
  have cases : first = 0 ∨ first = 1 := by
    simp only [← UInt64.toNat_inj, UInt64.toNat_zero, UInt64.toNat_one]
    omega
  refine ⟨t,c,e,ok,eq,a,?_,b,?_,?_⟩
  · rcases cases with rfl | rfl <;> exact x
  · rcases cases with rfl | rfl <;> exact y
  · rcases cases with rfl | rfl
    · change (e.readU64 (balance record)).toNat + 770240 + 930240 = 7186880 at money
      omega
    · change (e.readU64 (balance record)).toNat + 930240 + 770240 = 7186880 at money
      omega

end Foundra.AuraIndependentMarket.Payment.Example
