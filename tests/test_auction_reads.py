# SPDX-License-Identifier: Apache-2.0
"""Offline witness and changed-code controls for the auction order readers."""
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
import check_auction_reads as proof

PROBE = """
import SoraSwap.AuctionReads
open SoraSwap SoraSwap.AuctionReads

-- One active order witnesses composition with an explicit bid continuation.
def epoch : AuctionSettlement.Epoch := ⟨2,1000000,0,0,0,none,none⟩
def table : AuctionScan.Table :=
  ⟨some 21, fun j => some (200+j), fun _ => true, fun _ => some 9,
    fun _ => ⟨true,7,1000000,1⟩⟩
def place : Tail := fun _ s =>
  some (.ok (6117,AuctionLoop.set (AuctionLoop.set s 3 (.qty 7)) 5 (.int 1)))
theorem supplied : Crossing place table (fun _ => 1) 9 22 epoch := by
  intro first i id s a _ _ _ _ _ _ _ ready
  have cap : AuctionSettlement.Projection.capacity epoch ⟨true,7,1000000,1⟩ = 7 :=
    by decide +kernel
  have out : contribution table (fun _ => 1) epoch id a = (a.1+7,a.2) := by
    change (a.1 + AuctionSettlement.Projection.capacity epoch ⟨true,7,1000000,1⟩,a.2) = _
    rw [cap]
  rw [out]
  exact ⟨6117,_,rfl,ready,AuctionLoop.Supply.bid rfl rfl⟩

def entry : AuctionLoop.State where
  regs := fun i => match i with
    | 8 => .first (some 21)
    | 9 => .qty 0
    | 23 => .int 28
    | 24 => .int 1000000
    | 31 => .stack
    | _ => .unused
  frame := fun i => if i = 16 then .result else .unused
  output := fun _ => .unused

example : AuctionLoop.execute 22 (body table (fun _ => false) 9 place) entry =
    some (AuctionErrors.Projection.totals table (fun _ => 1) 9 22 epoch) := by
  have lot : AuctionSettlement.Projection.lot epoch = 0 := by decide +kernel
  exact linked ⟨rfl,rfl,rfl,rfl,by rw [lot]; rfl⟩ rfl supplied

def row (mode : Nat) : AuctionScan.Table :=
  {table with
    name := fun j => if mode = 0 then none else some (j+200)
    slot := fun _ => ⟨true,7,1000000,if mode = 1 ∨ mode = 2 then 0 else if mode = 3 then 2 else 1⟩
    hasOwner := fun _ => mode > 4
    storedEpoch := fun _ => if mode ≤ 5 then none else if mode = 6 then some 8 else some 9}

def projected (mode : Nat) : List Nat :=
  match AuctionLoop.execute 22 (body (row mode) (fun _ => mode == 1) 9 place) entry with
  | some (.ok z) => [z.bid,z.ask,z.volume]
  | some (.error (.owner j id)) => [24,1,j,id]
  | some (.error (.epoch j id)) => [24,2,j,id]
  | some (.error (.index j)) => [28,j]
  | _ => []

def altered (pc replacement : Nat) (reads : Reads) : Nat :=
  match execute (fun k => if k = pc then some replacement else program k) (start reads) 256 with
  | some .skip => 1
  | some .cross => 2
  | some (.abort _ code) => code
  | none => 0

def casesOfInterest :=
  [altered 0 0 (stored .same),                    -- unmodified eligible path
   altered 0 0 (stored .other),                   -- foreign epoch
   altered 0 0 (owned ++ [(.epoch,none)]),
   altered 0 0 [(.byIndex,none)],
   altered 89 0x2017001c (live ++ [(.owner,none)]), -- code 28 in place of 24
   altered 6201 0x200a0000 (stored .same),          -- force foreign
   altered 83 0x340a0009 (stored .same),           -- epoch lookup before owner
   altered 2908 0x4601f4ea (stored .same),         -- wrong helper PC
   altered 6182 0x311d0678 (stored .same),         -- wrong argument spill
   altered 113 0x20160001 (stored .same),          -- invalid Unit result
   altered 2945 0x30171f18 (stored .same),         -- corrupt saved scale
   altered 5973 0x340a0008 [(.byIndex,none)],      -- wrong map for index
   altered 6193 0x340a0009 (stored .same),         -- wrong current epoch path
   altered 32 0x200a0000 [(.byIndex,none)],        -- descriptor never published
   altered 35 0x200e0001 [(.byIndex,none)],        -- nonzero abort argument
   altered 0 0 (stored .same ++ [(.status,none)]), -- unused reply
   altered 0 0 [(.byIndex,some .name),(.byIndex,none)]]

#eval (List.range 8).map projected ++ [casesOfInterest]
"""


class AuctionReads(unittest.TestCase):
    def test_execution_and_controls(self):
        build_lean_modules("SoraSwap.AuctionReads")
        result = subprocess.run(
            ["lake", "env", "lean", "-DwarningAsError=true", "--stdin"],
            cwd=ROOT / "formal", text=True, input=PROBE, capture_output=True, timeout=60)
        self.assertEqual(result.returncode, 0, (result.stdout + result.stderr)[:1600])
        observed = json.loads(result.stdout)
        self.assertEqual(observed[:-1], [
            [28, 21], [0, 0, 0], [0, 0, 0], [0, 0, 0],
            [24, 1, 21, 221], [24, 2, 21, 221], [0, 0, 0], [7, 0, 0],
        ])
        self.assertEqual(observed[-1], [2, 1, 24, 28, 28, 1] + [0]*11)

    def test_instruction_and_model_drift(self):
        model = proof.MODEL.read_text()
        code = bytearray(4 * proof.loop.LENGTH)
        positions = set()
        for name, (pc, count) in proof.BLOCKS.items():
            words = model.split(f"def {name} : List Nat :=", 1)[1].split("]", 1)[0]
            opcodes = [int(w, 16) for w in re.findall(r"0x[0-9a-f]{8}", words)]
            pack_into(f"<{count}I", code, pc*4, *opcodes)
            positions.update(range(pc, pc+count))
        self.assertEqual(len(positions), 248)
        proof.fragments(code, model)
        for pc in positions:
            with self.subTest(pc=pc):
                code[pc*4] ^= 1
                with self.assertRaises(ValueError):
                    proof.fragments(code, model)
                code[pc*4] ^= 1
        for text in ("0x4601f322", "0x60000004", ".literal 8,.key .name", "k ≠ 296",
                     "s.pc = 6204", "s.pending.isEmpty", "t.hasOwner id", "pc (contribution",
                     ".abort .owner 24 =>", "t.storedEpoch id = some key"):
            with self.subTest(text=text):
                self.assertIn(text, model)
                with self.assertRaises(ValueError):
                    proof.fragments(code, model.replace(text, "changed", 1))

    @unittest.skipUnless(proof.loop.ARTIFACT.is_file(), "checked after artifact compilation")
    def test_current_artifact_and_offsets(self):
        proof.check()
        image = proof.loop.ARTIFACT.read_bytes()
        for i in proof.POINTERS.keys() | proof.WORDS.keys() | {3}:
            desc, = unpack_from("<Q", image, proof.loop.DIRECTORY + 16 + 8*i)
            changed = bytearray(image)
            changed[proof.loop.DIRECTORY + desc % (1 << 56)] ^= 1
            with self.assertRaises(ValueError):
                proof.literals(bytes(changed))
        for offset in (5691, 6881):
            changed = bytearray(image)
            changed[offset] ^= 1
            with self.assertRaises(ValueError):
                proof.callables(bytes(changed))
        budget, mapping = proof.sidecars(proof.loop.ARTIFACT, image)
        for rows, pc, field in ((budget, 69, "frame_bytes"), (budget, 2895, "pc_end"),
                                (mapping, 77, "byte_start"), (mapping, 6019, "pc_start")):
            record, = [r for r in rows if r["pc_start"] == pc*4]
            record[field] += 1
            with self.assertRaises(ValueError):
                proof.locations(budget, mapping, proof.loop.RETAINED.read_bytes())
            record[field] -= 1


if __name__ == "__main__":
    unittest.main()
