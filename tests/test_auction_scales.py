# SPDX-License-Identifier: Apache-2.0
"""Offline scale, ordering, and interpreter drift controls."""
import json
from pathlib import Path
import re
from struct import pack_into, unpack_from
import subprocess
import sys
import unittest

from lean_test_support import build_lean_modules

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
import check_auction_scales as proof

CASES = (None, 0, 1, 6, 18, 28)
PROGRAM = """
import SoraSwap.AuctionScales
open SoraSwap SoraSwap.AuctionScales
def observe (b q : Option (Fin 29)) (base quote : Bool) : List Nat :=
  match scales ⟨1,2,1,b,q⟩ base quote with
  | some (.ok (x,y)) => [x,y]
  | some (.error .base) => [1]
  | some (.error .quote) => [2]
  | _ => []

def grid : AuctionClose.Projection.Grid := ⟨1, 2, 1, none, none⟩
def disabled : AuctionSweep.Read := fun _ => .error .first
example : close grid disabled 1 true 0 1 1 false false = some (.ok ⟨none, true⟩) := by rfl
example : close grid disabled 1 false 1 5 4 false false = some (.error .early) := by rfl
example : close grid disabled 0 false 1 5 5 false false =
    some (.ok ⟨some (AuctionClose.Projection.blank grid 0,5), false⟩) := by rfl
"""


class ScaleTests(unittest.TestCase):
    def test_projection_and_order(self):
        build_lean_modules("SoraSwap.AuctionScales")
        rows, expected = [], []
        for base in (False, True):
            for quote in (False, True):
                for b in CASES:
                    for q in CASES:
                        x, y = ["none" if v is None else f"(some {v})" for v in (b, q)]
                        rows.append(f"observe {x} {y} {str(base).lower()} {str(quote).lower()}")
                        expected.append([1] if not base else [2] if not quote else
                                        [28 if v is None else v for v in (b, q)])
        result = subprocess.run(["lake", "env", "lean", "-DwarningAsError=true", "--stdin"],
                                cwd=ROOT / "formal", text=True, capture_output=True,
                                input=PROGRAM + "#eval [" + ",\n".join(rows) + "]\n")
        self.assertEqual(result.returncode, 0, result.stderr + result.stdout[:500])
        self.assertEqual(json.loads(result.stdout), expected)

    def test_interpreter_and_layout(self):
        model = proof.MODEL.read_text()
        code = bytearray(4*proof.loop.LENGTH)
        for name, (pc, count) in proof.BLOCKS.items():
            literal = model.split(f"def {name} : List Nat :=", 1)[1].split("]", 1)[0]
            words = [int(w, 16) for w in re.findall(r"0x[0-9a-f]{8}", literal)]
            self.assertEqual(len(words), count)
            pack_into(f"<{count}I", code, pc*4, *words)
        proof.fragments(code, model)
        for pc, count in proof.BLOCKS.values():
            for i in range(pc, pc+count):
                bad = bytearray(code)
                bad[4*i] ^= 1
                with self.subTest(word=i), self.assertRaises(ValueError):
                    proof.fragments(bad, model)
        for a, b in [("off = 48", "off = 56"), ("code = 35", "code = 34"),
                     ("some 28", "some 27"), ("s.memory 72", "s.memory 80"),
                     ("response base", "response quote"), ("raw 3,", "raw 4,")]:
            self.assertIn(a, model)
            with self.subTest(a=a), self.assertRaises(ValueError):
                proof.fragments(code, model.replace(a, b))
        proof.layout("\n" + proof.VIEW + "\n")
        with self.assertRaises(ValueError):
            proof.layout("\n" + proof.VIEW.replace("numeric_scale", "metadata") + "\n")

    @unittest.skipUnless(proof.loop.ARTIFACT.is_file(), "requires local image")
    def test_current_artifact(self):
        proof.check()
        data = proof.loop.ARTIFACT.read_bytes()
        for i in proof.POINTERS.keys() | proof.WORDS.keys() | {3}:
            ptr, = unpack_from("<Q", data, proof.loop.DIRECTORY + 16 + i*8)
            altered = bytearray(data)
            altered[proof.loop.DIRECTORY + ptr % (1 << 56)] ^= 1
            with self.subTest(i=i), self.assertRaises(ValueError):
                proof.frames(altered)
        altered = bytearray(data)
        altered[5778] ^= 1
        with self.assertRaises(ValueError):
            proof.frames(altered)


if __name__ == "__main__":
    unittest.main()
