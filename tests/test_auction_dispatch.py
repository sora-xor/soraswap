# SPDX-License-Identifier: Apache-2.0
"""Check dispatch paths and reject drift in code, ABI, keys and trace decoding."""
from itertools import product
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
import check_auction_dispatch as proof

PROGRAM = """
import SoraSwap.AuctionDispatch
open SoraSwap.AuctionDispatch
def observe (native active early empty success : Bool) : List Nat :=
  match trace native ⟨active,early,empty,success⟩ with
  | none => []
  | some (events, result) =>
    let out := match result with
      | .returned => 0 | .rejected code => code | .failedClear => 99
    (events.map fun e => match e with
      | .read .status => 1 | .read .deadline => 2 | .read .count => 3
      | .height => 4 | .clear => 5 | .writeZero => 6
      | .writeWinner => 7 | .disable => 8) ++ [out]
"""


def expected(native, active, early, empty, success):
    events = [1]
    if not active:
        return events + ([8, 0] if native else [7])
    if native:
        events.append(1)
    events.extend([4, 2])
    if early:
        return events + ([1, 0] if native else [8])
    events.append(3)
    if empty:
        events.append(6)
    else:
        events.append(5)
        if not success:
            return events + [99]
        events.append(7)
    return events + ([1, 8, 0] if native else [0])


class DispatchTests(unittest.TestCase):
    def test_dispatch(self):
        build_lean_modules("SoraSwap.AuctionDispatch")
        cases = list(product((True, False), repeat=5))
        calls = ["observe " + " ".join(str(x).lower() for x in xs) for xs in cases]
        result = subprocess.run(["lake", "env", "lean", "-DwarningAsError=true", "--stdin"],
                                cwd=ROOT / "formal", text=True, capture_output=True,
                                input=PROGRAM + "#eval [" + ",\n".join(calls) + "]\n")
        self.assertEqual(result.returncode, 0, result.stderr + result.stdout[:500])
        self.assertEqual(json.loads(result.stdout), [expected(*xs) for xs in cases])

    def test_interpreter(self):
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
        for a, b in [("now < deadline", "now ≤ deadline"), ("0x60000042", "0x60000043"),
                     ("pc = 783", "pc = 784"), ("1-n", "n"), ("sp+96", "sp+88"),
                     (".tick,.volume,.bids,.asks", ".tick,.volume,.asks,.bids"),
                     ("h.active &&", "false &&"), ("events.contains .disable", "true")]:
            self.assertIn(a, model)
            with self.subTest(a=a), self.assertRaises(ValueError):
                proof.fragments(code, model.replace(a, b))

    @unittest.skipUnless(proof.loop.ARTIFACT.is_file(), "requires local image")
    def test_current_artifact(self):
        proof.check()
        data = proof.loop.ARTIFACT.read_bytes()
        for i in proof.POINTERS.keys() | proof.WORDS.keys() | {1, 2, 3, 6, 39}:
            ptr, = unpack_from("<Q", data, proof.loop.DIRECTORY + 16 + i*8)
            altered = bytearray(data)
            altered[proof.loop.DIRECTORY + ptr % (1 << 56)] ^= 1
            with self.subTest(i=i), self.assertRaises(ValueError):
                proof.frames(altered)
        for offset, *_, name, start, end in proof.CALLS:
            altered = bytearray(data)
            altered[offset + data[offset]] ^= 1
            with self.subTest(name=name), self.assertRaises(ValueError):
                proof.frames(altered)
            source = bytearray(proof.loop.RETAINED.read_bytes())
            source[end-1] ^= 1
            with self.subTest(start=start), self.assertRaises(ValueError):
                proof.locations(*proof.sidecars(proof.loop.ARTIFACT, data), source)


if __name__ == "__main__":
    unittest.main()
