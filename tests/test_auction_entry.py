# SPDX-License-Identifier: Apache-2.0
"""Offline precision, rounding and first-index controls for totals_at_tick."""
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
import check_auction_entry as proof

PRICES = [(1, 0, 0), (1, 0, 28), (123456, 6, 2), (999999, 2, 2),
          (1000000, 2, 2), (1000001, 2, 2), (2000000, 28, 28), (999, 0, 3),
          (1000, 0, 3), (1, 28, 28), (1000000, 28, 0), (3000000, 5, 3)]


def expect(tick, base, quote):
    n, d = 10**base * 10**6, tick * 10**quote
    return [0 if n <= d else (n+d-1)//d, 0, base, tick]


PROBE = """
import SoraSwap.AuctionEntry
open SoraSwap SoraSwap.AuctionEntry
def table (first : Option Nat) : AuctionScan.Table :=
  ⟨first, fun j => some (j+70), fun _ => true, fun _ => some 9, fun _ => ⟨true,9,1000000,1⟩⟩
def image (first : Option Nat) : AuctionGrid.Image :=
  ⟨table first, fun _ => 1, 9, 8, fun _ => false, ⟨fun _ => false,fun _ => false,fun _ => false⟩⟩
def prices : List (Nat × Fin 29 × Fin 29) := PRICES

def projectPrice (price : Nat × Fin 29 × Fin 29) : List Nat :=
  let e : AuctionSettlement.Epoch := ⟨2,price.1,0,0,0,some price.2.1,some price.2.2⟩
  match enter (table (some 0)) e with
  | some s =>
    match s.regs 9,s.regs 8,s.regs 23,s.regs 24 with
    | .qty size,.first (some j),.int scale,.int tick => [size,j,scale,tick]
    | _,_,_,_ => []
  | none => []

def observe (first : Option Nat) (tick : Nat) : List Nat :=
  match readAt (image first) ⟨1,1000000,1,none,none⟩ tick with
  | some (.ok v) => [v.bid,v.ask,v.volume]
  | some (.error .first) => [28]
  | _ => []

def change (pc w k : Nat) := if k = pc then some w else program k
def altered (pc w : Nat) : Nat :=
  match trace (change pc w) true true with
  | some (true,true) => 1
  | some (false,true) => 2
  | _ => 0
def leave (pc w : Nat) := (restore (change pc w)).isSome.toNat

def controls :=
  [altered 0 0, altered 2506 0x41000002,  -- force the nonzero branch
   altered 216 0x340a0027,                -- replace the smallest unit with zero
   altered 213 0x20170002,                -- floor the unit
   altered 2486 0x46010d0e,               -- wrong tick price PC
   altered 2491 0x200c1800,               -- wrong divisor scale
   altered 5857 0x311f0558,               -- wrong save slot contents
   altered 5879 0x311d1790,               -- swapped quote scale
   altered 5890 0x340a0040,               -- next order instead of epoch
   altered 5905 0x340a0053,               -- wrong indexed map
   altered 5923 0x31161508,               -- option payload is its tag
   (trace (change 6156 0x200c0001) true false).isSome.toNat,
   leave 0 0, leave 6274 0x30090908, leave 6284 0x48001f00]
#eval prices.map projectPrice ++ [observe none 1000000,observe (some 8) 1000000,
  observe (some 7) 1000000,observe (some 7) 999999,controls]
""".replace("PRICES", repr(PRICES))


class AuctionEntry(unittest.TestCase):
    def test_units_and_paths(self):
        build_lean_modules("SoraSwap.AuctionEntry")
        result = subprocess.run(
            ["lake", "env", "lean", "-DwarningAsError=true", "--stdin"],
            cwd=ROOT / "formal", text=True, input=PROBE, capture_output=True, timeout=60)
        self.assertEqual(result.returncode, 0, (result.stdout + result.stderr)[:1600])
        observed = json.loads(result.stdout)
        self.assertEqual(observed[:-5], [expect(*price) for price in PRICES])
        self.assertEqual(observed[-5:-1], [[28], [0, 0, 0], [9, 0, 0], [8, 0, 0]])
        self.assertEqual(observed[-1], [1, 2] + [0]*10 + [1, 0, 0])

    def test_instruction_and_interpreter_drift(self):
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
        for text in ("0x4601f2a0", "0x62010147", "s.mem 264 ≠ .epoch", "a ≠ .literal 65",
                     "s.reads ≠ 2", "assetUnit e.quoteScale", "s.mem 320,s.mem 328",
                     "decodedLot e zero", "s.mem 280 ≠ .base", "i.missing"):
            self.assertIn(text, model)
            with self.assertRaises(ValueError, msg=text):
                proof.fragments(code, model.replace(text, "changed", 1))

    @unittest.skipUnless(proof.loop.ARTIFACT.is_file(), "checked after artifact compilation")
    def test_image_and_source(self):
        proof.check()
        image = proof.loop.ARTIFACT.read_bytes()
        for i in proof.POINTERS.keys() | proof.WORDS.keys():
            desc, = unpack_from("<Q", image, proof.loop.DIRECTORY + 16 + 8*i)
            changed = bytearray(image)
            changed[proof.loop.DIRECTORY + desc % (1 << 56)] ^= 1
            with self.assertRaises(ValueError):
                proof.literals(bytes(changed))
        for offset in (5822, 6605):
            changed = bytearray(image)
            changed[offset+1] ^= 1
            with self.assertRaises(ValueError):
                proof.callables(bytes(changed))
        source = proof.loop.RETAINED.read_bytes()
        budget, mapping = proof.sidecars(proof.loop.ARTIFACT, image)
        for rows, pc, field in ((budget, 207, "frame_bytes"), (budget, 2462, "pc_end"),
                                (mapping, 5890, "byte_start"), (mapping, 6152, "pc_end")):
            record, = [r for r in rows if r["pc_start"] == pc*4]
            record[field] += 1
            with self.assertRaises(ValueError):
                proof.locations(budget, mapping, source)
            record[field] -= 1
        for old in (b"size <= asset_unit", b"Rounding::ceil", b"let quantity smallest"):
            with self.assertRaises(ValueError):
                proof.locations(budget, mapping, source.replace(old, b"_"*len(old)))


if __name__ == "__main__":
    unittest.main()
