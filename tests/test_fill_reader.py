# SPDX-License-Identifier: Apache-2.0
"""Negative controls and kernel witnesses for the C10 fill reader."""

import os
from pathlib import Path
from struct import pack_into
import subprocess
import sys
import unittest

from lean_test_support import build_lean_modules
from test_c10_header import _body, _header, artifact

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
import check_fill_reader as reader  # noqa: E402

PROBE = r"""
import SoraSwap.FillReader
open SoraSwap FillReader
open FillHeap (Heap init commit store addr)
open SwapExecution (Write)

def dirty : Heap := fun _ => .quantity 99
def base := 2^64 - FillHeap.bytes
def r : Reg := fun i => if i = 6 then .raw base else .unused
def first : Write := ⟨-28,3,12,1⟩
def second : Write := ⟨9,81,6,20⟩
def stale := commit base (commit base (init base dirty) 0 first) 1 second
example : collect stale r = some [first,second] := rfl
example : collect (store stale base (.raw 0)) r = some [] := rfl
example : collect (store stale base (.raw 1)) r = some [first] := rfl
example : collect (store stale (addr base 1 0) (.quantity 0)) r = none := rfl
example : collect (store stale (addr base 1 3) (.raw 1)) r = none := rfl
example : collect (store stale (addr base 1 3) (.quantity 1)) r =
    some [first,⟨9,81,6,1⟩] := rfl
example : decode 0x460fffc1 = none := rfl
example : decode 0x303d0001 = none := rfl
example : decode 0x01b1aa01 = none := rfl
example : branch (fun _ => .unused) = none := rfl
example : branch (fun i => .raw (if i = 3 then 63 else 64)) = some 6809 := rfl
example : branch (fun _ => .raw 64) = some 6872 := rfl
"""


class FillReaderTests(unittest.TestCase):
    def test_instructions(self):
        # Encode the C10 register and immediate fields independently of Lean.
        code = bytearray(reader.LENGTH * 4)

        def word(op, dst, src, value=0):
            return op << 24 | dst << 19 | src << 14 | value

        def write(at, *ops):
            pack_into(f"<{len(ops)}I", code, 4 * at, *ops)

        write(6802, word(0x30, 5, 6), word(0x20, 22, 0), word(0x20, 4, 0, 1), word(0x20, 3, 22))
        write(6808, word(0x43, 3, 5, 6872 - 6808), word(0x20, 22, 0, 32),
              word(0x10, 21, 3, 22 << 9), word(0x01, 22, 6, 21 << 9))
        for i, dest in enumerate([7, 8, 23, 24]):
            write(6812 + 3*i, word(0x20, 21, 0, 16 + 8*i),
                  word(0x01, 20, 22, 21 << 9), word(0x30, dest, 20))
        write(6867, word(0x01, 22, 3, 4 << 9), word(0x20, 3, 22))
        write(6871, 0x46 << 24 | ((6808 - 6871) & 0x7ffff))
        model = reader.MODEL.read_text()
        reader.fragments(code, model)
        pcs = [*range(6802, 6806), *range(6808, 6824), 6867, 6868, 6871]
        self.assertEqual(pcs, [pc for start, size in reader.BLOCKS.values() for pc in range(start, start + size)])
        for pc in pcs:
            changed = bytearray(code)
            changed[4*pc] ^= 1
            with self.subTest(pc=pc), self.assertRaisesRegex(ValueError, "compiled pool instructions"):
                reader.fragments(changed, model)
        with self.assertRaisesRegex(ValueError, "instruction stream"):
            reader.check(artifact(code), model)
        with self.assertRaisesRegex(ValueError, "loadWords"):
            reader.fragments(code, model.replace("0x30c50000", "0x30bd0000"))
        with self.assertRaisesRegex(ValueError, "noncanonical"):
            reader.fragments(code, model.replace("0x20b00000", "20b00000"))
        with self.assertRaisesRegex(ValueError, "ambiguous"):
            reader.fragments(code, model + "\ndef guardWords : List Nat := [0x43194040]\n")
        with self.assertRaisesRegex(ValueError, "guardWords"):
            reader.fragments(code, model.replace("def guardWords", "/-\ndef guardWords") + "\n-/")

    def test_framing(self):
        model = reader.MODEL.read_text()
        code = bytes(reader.LENGTH * 4)
        raw = artifact(code)
        with self.assertRaisesRegex(ValueError, "C10 ABI"):
            reader.check(raw[:7] + b"\0" + raw[7:], model)
        with self.assertRaisesRegex(ValueError, "ordinary C10"):
            reader.check(_header(_body(mode=1), mode=1, cycles=1) + code, model)
        for changed in (raw[:-4], raw + bytes(4)):
            with self.subTest(size=len(changed)), self.assertRaisesRegex(ValueError, "instruction count"):
                reader.check(changed, model)

    @unittest.skipUnless(os.environ.get("SORASWAP_C10_ARTIFACTS"), "requires a selected C10 build")
    def test_compiled(self):
        raw = (Path(os.environ["SORASWAP_C10_ARTIFACTS"]) / "dlmm/dlmm_pool.to").read_bytes()
        model = reader.MODEL.read_text()
        reader.check(raw, model)
        with self.assertRaisesRegex(ValueError, "instruction stream"):
            reader.check(raw[:-1] + bytes([raw[-1] ^ 1]), model)

    def test_readback(self):
        build_lean_modules("SoraSwap.FillReader")
        result = subprocess.run(
            ["lake", "env", "lean", "-DwarningAsError=true", "--stdin"], cwd=ROOT / "formal",
            input=PROBE, text=True, capture_output=True, timeout=90,
        )
        self.assertEqual(result.returncode, 0, (result.stdout + result.stderr)[:1300])


if __name__ == "__main__":
    unittest.main()
