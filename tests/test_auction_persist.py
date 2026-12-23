# SPDX-License-Identifier: Apache-2.0
"""Offline storage journals, archive preservation and counterexamples."""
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
import check_auction_persist as proof

PROBE = """
import SoraSwap.AuctionPersist
open SoraSwap SoraSwap.AuctionPersist

def epoch : AuctionSettlement.Epoch := ⟨1,135,9,15,9,some 2,some 4⟩
def other : AuctionSettlement.Epoch := ⟨1,147,3,3,8,some 2,some 4⟩
def order : Field → Int
  | .status => 0
  | .tick => 1
  | .matched => 2
  | .bids => 3
  | .asks => 4
  | .slot => 5

def showWrite (w : Write) : List Int :=
  let k := match w.1 with
    | .current f => [0,order f]
    | .archive id f => [id,order f]
  k ++ match w.2 with
    | .integer v => [0,v]
    | .quantity q => [1,↑q]

def log (id : Int) : List (List Int) :=
  ((run id epoch 1234).getD []).map showWrite

def blank : Store := fun _ => none
def saved : Store := commit blank 7 epoch 1234
def second (id : Int) := commit saved id other 2345

def archive (s : Store) (id : Int) : List Int :=
  match readArchive s id (some 2) (some 4) with
  | none => []
  | some v => [v.status,v.tick,v.matched,v.bids,v.asks]

def mutate (pc word : Nat) : Int :=
  match trace (fun k => if k = pc then some word else program k) true with
  | none => 0
  | some j => if j = expected true then 1 else 2

def controls : List Int := [
  mutate 0 0, mutate 795 0x30091b18,  -- overwrite bid with ask
  mutate 799 0x340a001e,              -- integer encoded as Quantity
  mutate 820 0x340a002c,              -- lost scalar bid, archive read fails
  mutate 837 0x6000002c,              -- asset transfer in place of state write
  mutate 838 0x341c0006,              -- wrong status
  mutate 851 0x46010a1c,              -- wrong helper
  mutate 3453 0x41000002,             -- skip archive for positive key
  mutate 3473 0x340a004c,             -- archive status under tick
  mutate 3513 0x340a0029,             -- tick as epoch ID
  mutate 3548 0x340a002c,             -- read ask instead of bid
  mutate 3589 0x340a004e,             -- duplicate archive bid
  mutate 3600 0x20160001,             -- non-Unit result
  mutate 863 0x30011f10]              -- wrong return link

#eval [log 7, log 0, log (-1), [archive saved 7,archive (second 8) 7,
  archive (second 8) 8,archive (second 0) 0,archive (second 7) 7,controls]]
"""


class AuctionPersist(unittest.TestCase):
    def test_journals_and_controls(self):
        build_lean_modules("SoraSwap.AuctionPersist")
        result = subprocess.run(
            ["lake", "env", "lean", "-DwarningAsError=true", "--stdin"],
            cwd=ROOT / "formal", text=True, input=PROBE, capture_output=True, timeout=60)
        self.assertEqual(result.returncode, 0, (result.stdout + result.stderr)[:1600])
        observed = json.loads(result.stdout)
        current = [[0, 1, 0, 135], [0, 2, 1, 9], [0, 3, 1, 15],
                   [0, 4, 1, 9], [0, 5, 0, 1234], [0, 0, 0, 2]]
        archive = [[7, 0, 0, 2], [7, 1, 0, 135], [7, 2, 1, 9], [7, 3, 1, 15], [7, 4, 1, 9]]
        self.assertEqual(observed[:3], [current + archive, current, current])
        first, second = [2, 135, 9, 15, 9], [2, 147, 3, 3, 8]
        self.assertEqual(observed[3][:-1], [first, first, second, [], second])
        self.assertEqual(observed[3][-1], [1, 2, 0, 0, 0, 0, 0, 2, 2, 0, 2, 2, 0, 0])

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
        for text in ("0x46010a1b", "0x60000051", "s.out ≠ .raw 0", "b ≠ .encoded .epoch",
                     "writes.lookup", "if id > 0", "archive id .asks", "w :: s.events.calls",
                     "readFields s (.archive id)", "x.epoch x.now"):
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
        for offset in (6016, 7037):
            changed = bytearray(image)
            changed[offset+1] ^= 1
            with self.assertRaises(ValueError):
                proof.callables(bytes(changed))
        source = proof.loop.RETAINED.read_bytes()
        budget, mapping = proof.sidecars(proof.loop.ARTIFACT, image)
        for rows, pc, field in ((budget, 783, "frame_bytes"), (budget, 3438, "pc_end"),
                                (mapping, 838, "byte_start"), (mapping, 3571, "pc_end")):
            record, = [r for r in rows if r["pc_start"] == pc*4]
            record[field] += 1
            with self.assertRaises(ValueError):
                proof.locations(budget, mapping, source)
            record[field] -= 1
        for old in (b"if EpochId > 0", b"EpochStatus = 2", b"EpochClearingBaseById[EpochId]"):
            with self.assertRaises(ValueError):
                proof.locations(budget, mapping, source.replace(old, b"_"*len(old)))


if __name__ == "__main__":
    unittest.main()
