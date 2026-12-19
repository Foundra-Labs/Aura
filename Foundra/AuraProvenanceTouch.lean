import LeanSVM.Verify.Specs

/-! The V9 observation transaction is exactly two top-level instructions.
    The native P-256 precompile verifies two signatures over the same 32 bytes.
    The current program checks the signer keys, message and all slice offsets
    through the authenticated Instructions sysvar. No signature parsing or
    curve arithmetic is delegated to the submitter. -/
set_option warningAsError true
open LeanSVM
namespace Foundra.AuraProvenanceTouch

-- Sysvar1nstructions1111111111111111111111111
@[noinline] def sysvar (instructions : AccountView) : SolanaM Unit := do
  AccountView.requireNonDup instructions
  let k := AccountView.keyPtr instructions
  let a ← loadU64 k 0
  let b ← loadU64 k 8
  let c ← loadU64 k 16
  let d ← loadU64 k 24
  SolanaM.require (a == 0x66d17b1817d5a706 && b == 0xc0c2fd5504d4da35 &&
    c == 0xa57556218fc624c1 && d == 0x000000085fcbbadb) Err.invalidArgument

-- Exactly two instructions. Six bytes for the count and offset directory,
-- then a 292-byte instruction with no accounts and 256 bytes of data.
@[noinline] def directory (p : Ptr) : SolanaM Unit := do
  let n ← loadU16 p 0
  let first ← loadU16 p 2
  let second ← loadU16 p 4
  let accounts ← loadU16 p 6
  let size ← loadU16 p 40
  SolanaM.require (n == 2 && first == 6 && second == 298 &&
    accounts == 0 && size == 256) Err.invalidInstructionData

-- Secp256r1SigVerify1111111111111111111111111
@[noinline] def native (p : Ptr) : SolanaM Unit := do
  let a ← loadU64 p 8
  let b ← loadU64 p 16
  let c ← loadU64 p 24
  let d ← loadU64 p 32
  SolanaM.require (a == 0xb571ea2fec0d9206 && b == 0x03a92d744d8123b7 &&
    c == 0x565d79db5fe7831c && d == 0x000000208047758e) Err.invalidInstructionData

-- Each account in the Instructions sysvar takes 33 bytes. The current
-- top-level instruction must target this program, with no trailing data.
@[noinline] def current (p program size : Ptr) : SolanaM Unit := do
  let n ← loadU16 p 298
  let target := 300 + 33 * n.toUInt64
  SolanaM.require (target + 36 <= size) Err.invalidInstructionData
  requireKeyEq (p + target) program Err.invalidInstructionData
  let len ← loadU16 (p + target) 32
  SolanaM.require (target + 36 + len.toUInt64 == size) Err.invalidInstructionData
  let index ← loadU16 p (size - 2)
  SolanaM.require (index == 1) Err.invalidInstructionData

-- The three instruction indices must all be u16::MAX (local data).
-- Both signatures cover exactly bytes [224,256) of the first payload.
@[noinline] def offsets (p : Ptr) (sig key : UInt16) : SolanaM Unit := do
  let signature ← loadU16 p 0
  let signatureIx ← loadU16 p 2
  let publicKey ← loadU16 p 4
  let publicKeyIx ← loadU16 p 6
  let message ← loadU16 p 8
  let messageLen ← loadU16 p 10
  let messageIx ← loadU16 p 12
  SolanaM.require (signature == sig && signatureIx == 65535 &&
    publicKey == key && publicKeyIx == 65535 && message == 224 &&
    messageLen == 32 && messageIx == 65535) Err.invalidInstructionData

-- The registered representation is [x:32, compressed point tag:u64].
@[noinline] def compressed (wire pinned : Ptr) : SolanaM Unit := do
  let tag ← loadU8 wire 0
  let stored ← loadU64 pinned 32
  SolanaM.require ((stored == 2 || stored == 3) && tag.toUInt64 == stored)
    Err.invalidInstructionData
  requireKeyEq (wire + 1) pinned Err.invalidInstructionData

@[noinline] def payload (p credential sensor digest : Ptr) : SolanaM Unit := do
  let header ← loadU16 p 0
  SolanaM.require (header == 2) Err.invalidInstructionData
  offsets (p + 2) 63 30
  offsets (p + 16) 160 127
  compressed (p + 30) credential
  compressed (p + 127) sensor
  requireKeyEq (p + 224) digest Err.invalidInstructionData

@[noinline] def check (instructions : AccountView) (program credential sensor digest : Ptr) :
    SolanaM Unit := do
  sysvar instructions
  let size ← AccountView.dataLen instructions
  SolanaM.require (336 <= size) Err.invalidInstructionData
  let p := AccountView.dataPtr instructions
  directory p
  native p
  current p program size
  payload (p + 42) credential sensor digest

end Foundra.AuraProvenanceTouch
