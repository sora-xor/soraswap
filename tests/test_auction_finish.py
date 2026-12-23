# SPDX-License-Identifier: Apache-2.0
"""Offline controls for midpoint selection and the compiled result table."""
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
import check_auction_finish as proof

# First, last, spacing, best volume, midpoint response. The initial
# winning pair is (10,8), with volume 8 and absolute imbalance 2.
CASES = [(7, 32, 5, 0, 0), (7, 7, 5, 8, 0), (7, 12, 5, 8, 0),
         (32, 7, 5, 8, 0), (7, 32, 5, 8, 0), (7, 32, 5, 8, 1),
         (7, 32, 5, 8, 2), (7, 32, 5, 8, 3), (7, 27, 5, 8, 3),
         (5, 11, 3, 8, 3), (1, 64, 1, 8, 3), (1, 7, 3, 8, 0)]


def expected(first, last, spacing, volume, reply):
    if not volume:
        return [0, 0, 0, 0]
    steps = (last - first) // (2*spacing)
    if steps > 0:
        middle = first + steps*spacing
        if not reply:
            return [28, middle]
        bid, ask = {1: (7, 9), 2: (11, 8), 3: (8, 10)}[reply]
        if min(bid, ask) == volume and abs(bid-ask) == 2:
            return [middle, volume, bid, ask]
    return [first, volume, 10, 8]


PROBE = """
import SoraSwap.AuctionFinish
open SoraSwap SoraSwap.AuctionFinish
def casesOfInterest : List (Nat × Nat × Nat × Nat × Nat) := CASES
def read (k : Nat) : Reader := fun p =>
  match k with
  | 1 => .ok ⟨7,9,7⟩
  | 2 => .ok ⟨11,8,8⟩
  | 3 => .ok ⟨8,10,8⟩
  | _ => .error (.index p)

def project (input : Nat × Nat × Nat × Nat × Nat) : List Nat :=
  let (lo,hi,d,m,k) := input
  let g : AuctionClose.Projection.Grid := ⟨1,64,d,some 2,some 4⟩
  match run (read k) g ⟨lo,hi,m,2,10,8⟩ with
  | some (.error (.index p)) => [28,p]
  | some (.ok e) =>
    if e.baseScale = some 2 ∧ e.quoteScale = some 4 then [e.tick,e.matched,e.bids,e.asks] else []
  | _ => []

def change (atPC replacement : Nat) : Nat :=
  let code := fun k => if k = atPC then some replacement else program k
  match trace code start 160 with
  | none => 0
  | some t => if t = expected then 1 else 2

def controls := [
  change 0 0,
  change 1124 0x400a0002, -- reverse empty branch
  change 1333 0x62010105, -- add endpoints
  change 1347 0x340b0006, -- wrong divisor
  change 1366 0x62010106, -- subtract spacing
  change 1377 0x311d1b90, -- wrong base scale location
  change 1386 0x46011172, -- wrong helper
  change 1391 0x30161b88, -- compare ask in place of volume
  change 1395 0x410a0002, -- recheck gap on wrong arm
  change 1413 0x311d1788, -- distance between bid and itself
  change 1420 0x46010890, -- wrong distance PC
  change 1405 0x311d0910, -- overwrite bid field with ask
  change 1438 0x301b1f68, -- fallback bid from ask
  change 1443 0x350b0011, -- wrong width
  change 1481 0x30181bc0, -- wrong saved register
  change 1485 0x48001f00] -- wrong return link
#eval casesOfInterest.map project ++ [controls]
""".replace("CASES", repr(CASES))


class AuctionFinish(unittest.TestCase):
    def test_midpoints_and_controls(self):
        build_lean_modules("SoraSwap.AuctionFinish")
        result = subprocess.run(
            ["lake", "env", "lean", "-DwarningAsError=true", "--stdin"],
            cwd=ROOT / "formal", text=True, input=PROBE, capture_output=True, timeout=60)
        self.assertEqual(result.returncode, 0, (result.stdout + result.stderr)[:1600])
        observed = json.loads(result.stdout)
        self.assertEqual(observed[:-1], [expected(*case) for case in CASES])
        self.assertEqual(observed[-1], [1, 2, 2, 2, 2, 0, 0, 2, 2, 2, 0, 2, 2, 0, 0, 0])

    def test_changed_projection(self):
        model = proof.MODEL.read_text()
        code = bytearray(4*proof.loop.LENGTH)
        for name, (pc, count) in proof.BLOCKS.items():
            body, = re.findall(rf"^def {name} : List Nat :=\s*\[([^\]]+)\]$", model, re.M)
            pack_into(f"<{count}I", code, 4*pc, *(int(x, 16) for x in body.split(",")))
        proof.fragments(code, model)
        for start, count in proof.BLOCKS.values():
            for pc in range(start, start + count):
                code[pc*4] ^= 1
                with self.assertRaises(ValueError, msg=f"word {pc}"):
                    proof.fragments(code, model)
                code[pc*4] ^= 1
        with self.assertRaises(ValueError):
            proof.fragments(code[:-4], model)
        for text in ("0x46011171", "0x4601088f", "afterCall s 3 3", "s.output 24",
                     ".tdiv (b.eval", "dst = 3611", ".distance .bid .ask", "reg s 31 ≠ .address 304",
                     "s.frame 264 ≠ .quote", "(read (p.eval g w).toNat).bind"):
            self.assertIn(text, model)
            with self.assertRaises(ValueError, msg=text):
                proof.fragments(code, model.replace(text, "changed", 1))

    @unittest.skipUnless(proof.loop.ARTIFACT.is_file(), "checked after artifact compilation")
    def test_current_image_and_mapping(self):
        proof.check()
        image = proof.loop.ARTIFACT.read_bytes()
        for i in proof.POINTERS.keys() | proof.WORDS.keys():
            desc, = unpack_from("<Q", image, proof.loop.DIRECTORY + 16 + 8*i)
            changed = bytearray(image)
            changed[proof.loop.DIRECTORY + desc % (1 << 56)] ^= 1
            with self.assertRaises(ValueError):
                proof.literals(bytes(changed))
        for offset in (6197, 7079):
            changed = bytearray(image)
            changed[offset+1] ^= 1
            with self.assertRaises(ValueError):
                proof.callables(bytes(changed))
        source = proof.loop.RETAINED.read_bytes()
        budget, mapping = proof.sidecars(proof.loop.ARTIFACT, image)
        for rows, pc, field in ((budget, 3611, "frame_bytes"), (budget, 1003, "pc_end"),
                                (mapping, 1410, "byte_start"), (mapping, 1431, "pc_end")):
            record, = [r for r in rows if r["pc_start"] == pc*4]
            record[field] += 1
            with self.assertRaises(ValueError):
                proof.locations(budget, mapping, source)
            record[field] -= 1
        for old in (b"if left >= right", b"midpoint_steps > 0", b"totals.2 == best_base && quantity"):
            with self.assertRaises(ValueError):
                proof.locations(budget, mapping, source.replace(old, b"_"*len(old)))


if __name__ == "__main__":
    unittest.main()
