# SPDX-License-Identifier: Apache-2.0
"""Independent synthetic prices, emitted path controls and artifact drift."""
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
import check_auction_crossing as proof

# Side, amount (ticks of its own asset), limit. The order at 7 has
# missing limit and therefore crosses as an ask at every positive price.
ROWS = [(1, 31, 1000000), (2, 109, 1000000), (1, 17, 2000000), (2, 71, 123456),
        (0, 9, 2000000), (-1, 81, 123456), (3, 90, 1000000), (2, 13, 0),
        (1, 0, 3000000), (2, 0, 0), (1, 19, 0), (2, 101, 1300000)]
PRICES = [(1, 0, 0), (123456, 2, 1), (999999, 4, 1), (1000000, 0, 0),
          (1000000, 1, 4), (1300000, 2, 1), (2000000, 2, 2), (2000001, 4, 0)]


def expected(tick, base, quote):
    # Base ticks affordable per quote tick, independently using the
    # two asset precisions. A lot is worth at least one quote tick.
    num = 10**base * 10**6
    den = 10**quote * tick
    lot = (num + den - 1) // den
    bid = sum((x*num//den)//lot*lot for k, x, p in ROWS if k == 1 and p >= tick)
    ask = sum(x//lot*lot for k, x, p in ROWS if k == 2 and p <= tick)
    return [bid, ask, min(bid, ask)]


PROBE = """
import SoraSwap.AuctionCrossing
open SoraSwap SoraSwap.AuctionCrossing
def rows : List (Int × Nat × Nat) := ROWS
def prices : List (Nat × Fin 29 × Fin 29) := PRICES
def row (id : Nat) := rows[id]?.getD (0,0,0)
def side (id : Nat) := (row id).1
def table : AuctionScan.Table :=
  ⟨some 21, fun j => some (j-21), fun _ => true, fun _ => some 9,
    fun i => ⟨side i != 1,(row i).2.1,(row i).2.2,1⟩⟩
def missing : Missing := ⟨fun i => i == 4, fun i => i == 7, fun i => i == 8⟩
def entry (e : AuctionSettlement.Epoch) : AuctionLoop.State where
  regs := fun i => match i with
    | 8 => .first (some 21)
    | 9 => .qty (AuctionSettlement.Projection.lot e)
    | 23 => .int (e.baseScale.getD 28).val
    | 24 => .int e.tick
    | 31 => .stack
    | _ => .unused
  frame := fun i => if i = 16 then .result else .unused
  output := fun _ => .unused

example (e : AuctionSettlement.Epoch) (pos : 0 < e.tick) :
    AuctionLoop.execute 33 (AuctionReads.body table (fun _ => false) 9 (tail table side e missing))
      (entry e) = some (AuctionErrors.Projection.totals table side 9 33 e) :=
  linked ⟨rfl,rfl,rfl,rfl,rfl⟩ rfl pos

def projected (price : Nat × Fin 29 × Fin 29) : List Nat :=
  let e : AuctionSettlement.Epoch := ⟨2,price.1,0,0,0,some price.2.1,some price.2.2⟩
  let body := AuctionReads.body table (fun _ => false) 9 (tail table side e missing)
  match AuctionLoop.execute (21+rows.length) body (entry e) with
  | some (.ok z) => [z.bid,z.ask,z.volume]
  | _ => []

def swap (atPC replacement k : Nat) := if k = atPC then some replacement else program k
def route (pc word : Nat) : Nat :=
  match execute (swap pc word) (inspect (some (.side .bid)) (some .above)) 192 with
  | some .skip => 1
  | some (.prepare .bid) => 2
  | _ => 0
def amount (pc word : Nat) : Nat :=
  match run (swap pc word) (prepare .bid (some (.quantity (.raw .deposit))) false) with
  | some (.supply .bid (.multiple .divided)) => 1
  | _ => 0
def controls :=
  [route 0 0, route 2859 0x6201010d,   -- GE changed to LE
   route 6207 0x311d1788,              -- caller passes scale for tick
   route 2892 0x30181f28,              -- restore scale for tick
   route 6075 0x340a0048,              -- read limit in place of side
   route 6214 0x4601f279,              -- wrong target
   amount 0 0, amount 6104 0x311d1790, -- wrong argument
   amount 2715 0x340a0001,             -- integer decoder
   amount 5839 0x340b000e,             -- replace million by one
   amount 753 0x20170001,              -- wrong mode
   amount 6319 0x340c000c,             -- wrong count scale
   amount 6328 0x340d0006,             -- wrong product scale
   amount 780 0x30011f08,              -- wrong link
   amount 6116 0x30051b80]             -- clobbered side
#eval prices.map projected ++ [controls]
""".replace("ROWS", repr(ROWS)).replace("PRICES", repr(PRICES))


class AuctionCrossing(unittest.TestCase):
    def test_execution_and_controls(self):
        build_lean_modules("SoraSwap.AuctionCrossing")
        result = subprocess.run(
            ["lake", "env", "lean", "-DwarningAsError=true", "--stdin"],
            cwd=ROOT / "formal", text=True, input=PROBE, capture_output=True, timeout=100)
        self.assertEqual(result.returncode, 0, (result.stdout + result.stderr)[:1600])
        observed = json.loads(result.stdout)
        self.assertEqual(observed[:-1], [expected(*price) for price in PRICES])
        self.assertEqual(observed[-1], [2, 1, 0, 0, 0, 0, 1] + [0]*8)

    def test_changed_words_and_projection(self):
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
        for text in ("0x62010147", "0x4601ead3", "pc < 6066", "a = .publishedTick",
                     "k < 296", ".literal 86", "s.reads ≠ [.side,.limit,.side]",
                     "e.tick * unit", "let .supply", "x = 0 ∧ missing"):
            self.assertIn(text, model)
            with self.assertRaises(ValueError, msg=text):
                proof.fragments(code, model.replace(text, "changed", 1))

    @unittest.skipUnless(proof.loop.ARTIFACT.is_file(), "checked after artifact compilation")
    def test_artifact_and_offsets(self):
        proof.check()
        image = proof.loop.ARTIFACT.read_bytes()
        for i in proof.POINTERS.keys() | proof.WORDS.keys():
            desc, = unpack_from("<Q", image, proof.loop.DIRECTORY + 16 + 8*i)
            changed = bytearray(image)
            changed[proof.loop.DIRECTORY + desc % (1 << 56)] ^= 1
            with self.assertRaises(ValueError):
                proof.literals(bytes(changed))
        for offset, *_ in proof.HELPERS:
            changed = bytearray(image)
            changed[offset+1] ^= 1
            with self.assertRaises(ValueError):
                proof.callables(bytes(changed))
        source = proof.loop.RETAINED.read_bytes()
        budget, mapping = proof.sidecars(proof.loop.ARTIFACT, image)
        for rows, pc, field in ((budget, 692, "frame_bytes"), (budget, 6288, "pc_end"),
                                (mapping, 746, "byte_start"), (mapping, 6100, "pc_start")):
            record, = [r for r in rows if r["pc_start"] == pc*4]
            record[field] += 1
            with self.assertRaises(ValueError):
                proof.locations(budget, mapping, source)
            record[field] -= 1
        for old in (b"mode: Rounding::floor", b"side == 2 && limit <= tick", b"1_000_000;"):
            start = source.index(old, 7582)
            with self.assertRaises(ValueError):
                proof.locations(budget, mapping, source[:start] + b"_" + source[start+1:])


if __name__ == "__main__":
    unittest.main()
