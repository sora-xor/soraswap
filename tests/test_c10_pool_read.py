# SPDX-License-Identifier: Apache-2.0
"""Check the DLMM quantity reader on a synthetic guest with a private helper."""
from pathlib import Path
import sys
import unittest

from lean_test_support import build_lean_modules

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
from check_asset_access import check_bundle


class PoolRead(unittest.TestCase):
    def test_guest_pointer_and_envelope(self):
        build_lean_modules("SoraSwap.CodeC10PoolRead", "SoraSwap.CodeC10FrameChecks",
                           "SoraSwap.CodeC10HubReturnChecks")
        check_bundle("""
import SoraSwap.CodeC10PoolRead
import SoraSwap.CodeC10FrameChecks
import SoraSwap.CodeC10HubReturnChecks
open SoraSwap
open CodeC10FrameChecks (ctx entry start)
open CodeC10HubReturnChecks (source packet amount)
open CodeC10PoolRead (decode read)
open StatePrincipals (codec)
open CodeC10Region (Memory Store)
open SigningFiles (Bytes)

set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 512
set_option Elab.async false

-- Relay one pointer through the helper and root result tables. The
-- host replaces the pointed quantity in the same guest execution.
def regs : CodeC10ControlStep.Bank := fun i => if i = 12 then 0x100008 else start i
def payload := NumericFrame.envelope ⟨.quantity,36,0⟩
def guest (bytes : Bytes) : CodeC10Guest.Context :=
  {ctx true with host := fun _ _ b _ => some ⟨[],[
    CodeC10WordMemory.store (b 12).toNat 0x110000,
    ⟨⟨0x110000,0x110000+bytes.length⟩,fun i => (bytes[i]?.getD 0).toBitVec⟩]⟩}

example : decode codec source packet (amount 35) =
    some (35*10^28,NumericFrame.envelope ⟨.quantity,35,0⟩) := by decide +kernel

theorem completed : read codec source (guest payload) entry regs (amount 35) 18 =
    some (36*10^28,payload) := by decide +kernel

example {d : CodeC10FrameAccess.Frame} {m : Memory}
    (init : CodeC10Guest.setup (guest payload) entry regs = some d)
    (same : CodeC10GuestPrivacy.Fresh d (amount 35) m) :
    CodeC10PoolRead.Output codec source (guest payload) entry regs m 18 (36*10^28) payload := by
  apply CodeC10PoolRead.output
  rw [← CodeC10PoolRead.unchanged init same]
  exact completed

-- Truncation, mislabelled numeric type, access to stale stack, a private
-- envelope byte and an incomplete heap allocation must all fail.
example : read codec source (guest payload) entry regs (amount 35) 17 = none ∧
    read codec source (guest (NumericFrame.envelope ⟨.integer,36,0⟩)) entry regs (amount 35) 18 = none ∧
    decode codec source {packet with byteAt := (CodeC10WordMemory.store 0 0x300000).byteAt}
      (CodeC10ArgumentHeap.copy (fun _ => 0) 0x300000 payload) = none ∧
    decode codec {source with labels := [⟨0x110001,0x110002⟩]} packet (amount 36) = none ∧
    decode codec {source with heap := 0x110002} packet (amount 36) = none := by
  decide +kernel
""", ROOT / "formal")


if __name__ == "__main__":
    unittest.main()
