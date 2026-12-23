# SPDX-License-Identifier: Apache-2.0
"""Kernel controls for changed register provenance in a compiled swap loop."""

from pathlib import Path
import subprocess
import unittest

from lean_test_support import build_lean_modules

ROOT = Path(__file__).resolve().parents[1]
PROBE = r"""
import SoraSwap.FillPosting
open SoraSwap.FillPosting

set_option maxRecDepth 10000
set_option maxHeartbeats 2500000

def actions (program : List Nat) :=
  (trace program).map (fun result => result.2.1)

example : actions block = some expected := by decide
-- Store the quote instead of the base at the first key.
example : actions (block.set 9 0x31bfc098) = some
    [.set .base .key .quote,.set .quote .key .quote,.call 2304 .key .fee .direction] := by decide
-- Route both writes to the same map.
example : actions (block.set 6 0x34500014) = some
    [.set .quote .key .base,.set .quote .key .quote,.call 2304 .key .fee .direction] := by decide
-- Cross the key and quantity schemas.
example : actions (block.set 1 0x34500013) = none := by decide
-- Pass the reserve instead of the fee, or jump to a different method.
example : actions (block.set 35 0x31bfc0a8) = some
    [.set .base .key .base,.set .quote .key .quote,.call 2304 .key .quote .direction] := by decide
example : actions (block.set 42 0x460fee2f) = some
    [.set .base .key .base,.set .quote .key .quote,.call 2305 .key .fee .direction] := by decide
-- Change the argument count, set a reserved literal bit, drop the link or shift the cursor spill.
example : actions (block.set 39 0x35580001) = none := by decide
example : actions (block.set 39 0x35590008) = none := by decide
example : actions (block.set 42 0x4607ee35) = none := by decide
example : save (cursorSave.set 1 0x31efc048) 6869 7 .key = none := by decide
"""


class FillPostingTests(unittest.TestCase):
    def test_symbolic_execution(self):
        build_lean_modules("SoraSwap.FillPosting")
        result = subprocess.run(
            ["lake", "env", "lean", "-DwarningAsError=true", "--stdin"], cwd=ROOT / "formal",
            input=PROBE, text=True, capture_output=True, timeout=90,
        )
        self.assertEqual(result.returncode, 0, (result.stdout + result.stderr)[:1600])


if __name__ == "__main__":
    unittest.main()
