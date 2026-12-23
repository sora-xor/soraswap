# SPDX-License-Identifier: Apache-2.0
"""Compiled fill publication and readback on typed synthetic inputs."""

import json
import os
from pathlib import Path
from struct import unpack_from
import subprocess
import sys
import unittest

from lean_test_support import build_lean_modules

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
import check_fill_publish as check  # noqa: E402

posting = check.posting
reader = check.reader
BUILD = os.environ.get("SORASWAP_C10_ARTIFACTS")
POOL = Path(BUILD) / "dlmm/dlmm_pool.to" if BUILD else reader.ARTIFACT
PROBE = r"""
import Lean
import SoraSwap.FillProgram
import SoraSwap.TwammExample

open SoraSwap
open TwammExample (u)
open FillPush (program run initial)
def fixture (b : Bool) : SwapExecution.Pool :=
  {TwammExample.pool with cfg := {TwammExample.pool.cfg with baseInput := b}}
def old : FillHeap.Heap := fun _ => .quantity 345
def append (b : Bool) (gross out i : Nat) : List Nat := Id.run do
  let h := FillHeap.store (FillHeap.init 4096 old) 4096 (.raw i)
  let some (l,a,m) := FillPublish.step (fixture b) ⟨7,gross*u,out*u,1000*u,5*u⟩ 4096 h | return []
  let .raw n := m 4096 | return []
  if n = i then return [l,a,n]
  let some w := FillHeap.fields 4096 m i | return []
  return [l,a,n,w.key.toNat,w.base,w.quoteReserve,w.fee]

def readBack (b : Bool) : List Nat := Id.run do
  let some (l,a,m) := FillPublish.walk (fixture b) 4096 [7,9] (200*u) 0 (FillHeap.init 4096 old)
    | return []
  let some ws := FillReader.collect m (fun i => if i = 6 then .raw 4096 else .unused)
    | return []
  return [l,a] ++ ws.flatMap (fun w => [w.key.toNat,w.base,w.quoteReserve,w.fee])

def edit (atPC word : Nat) (base room : Bool := true) :=
  let c : FillPush.Tests := ⟨true,true,base,room⟩
  run (fun pc => if pc = atPC then some word else program pc) c initial 320 !=
    some (FillPush.expected c)

def mutations :=
  [edit 3007 0x20480001, edit 3012 0x3468000c, edit 3044 0x60010124,
   edit 7720 0x305fc090, edit 7751 0x60010143, edit 7755 0x20880041,
   edit 7757 0x20880018, edit 7764 0x31abc000, edit 7765 0x20800020,
   edit 7775 0x31e3c000, edit 7776 0x20a80002, edit 7779 0x3196c000,
   edit 7792 0x31354000, edit 7798 0x2028000b true false, edit 7815 0x60010144, edit 7890 0x30dfc0c0 false true]

def guardCases : List Nat :=
  [(false,true,false,false),(true,true,false,false),(true,true,true,false),
   (true,false,false,true),(true,true,true,true)].map fun (u,f,c,m) =>
    match FillExit.run FillExit.exitCode ⟨u,f,c,m⟩ with
    | some .success => 1
    | some (.rejected code) => code
    | none => 0

def estimated (a low : Nat) (full : Bool) : List Nat := Id.run do
  let some (used,out,m) := FillProgram.planner (fixture true) (a*u) (low*u) 4096 full old | return []
  let some ws := FillReader.collect m (fun i => if i = 6 then .raw 4096 else .unused)
    | return []
  return [used,out,ws.length]

def changedExit (pc word : Nat) :=
  FillExit.run (FillExit.exitCode.set (pc-7383) word) ⟨true,true,true,true⟩ != some .success

#eval IO.println (Lean.toJson [append true 100 99 63,append false 100 99 0,
  append false 100 99 64,append true 100 0 64,append false 0 10 7,readBack true,readBack false,
  mutations.map Bool.toNat,guardCases,estimated 100 99 true,estimated 100 100 true,
  estimated 0 0 false,estimated 2000 1 true,estimated 2000 1 false,
  [changedExit 7420 0x305fc018, changedExit 7430 0x31df4000,
   changedExit 7434 0x31df4008, changedExit 7447 0x300fc010].map Bool.toNat]).compress
"""


class FillPublishProof(unittest.TestCase):
    def test_readback_and_guards(self):
        build_lean_modules("SoraSwap.FillProgram", "SoraSwap.TwammExample")
        result = subprocess.run(
            ["lake", "env", "lean", "-DwarningAsError=true", "--stdin"], cwd=ROOT / "formal",
            input=PROBE, text=True, capture_output=True, timeout=180,
        )
        self.assertEqual(result.returncode, 0, (result.stdout + result.stderr)[:1300])
        u = 10**13  # TwammExample.u
        self.assertEqual(json.loads(result.stdout), [
            [900*u, 104*u, 64, 7, 1099*u, 901*u, u], [900*u, 104*u, 1, 7, 901*u, 1099*u, u], [],
            [1000*u, 5*u, 64], [1000*u, 5*u, 7],
            [0, 198*u, 7, 1198*u, 802*u, 2*u], [0, 198*u, 7, 802*u, 1198*u, 2*u], [1] * 16,
            [29, 30, 31, 1, 1], [100*u, 99*u, 1], [], [], [],
            # The gross input is 1000u / 0.99, rounded up to one base unit.
            [-(-1000*u*100 // 99), 1000*u, 1], [1] * 4,
        ])


@unittest.skipUnless(BUILD or POOL.is_file(), "requires a local profile build")
class FillPublishArtifact(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.image = POOL.read_bytes()
        cls.model = check.MODEL.read_text()

    def test_ranges(self):
        check.check(POOL)
        self.assertEqual(sorted(pc for start, size in check.BLOCKS.values()
                                for pc in range(start, start + size)),
                         [*range(2991, 3052), *range(7701, 7822), *range(7885, 7917)])
        self.assertEqual(sorted(pc for start, size in check.EXIT_BLOCKS.values()
                                for pc in range(start, start + size)),
                         [*range(7134, 7156), *range(7310, 7331), *range(7383, 7450)])
        self.assertEqual(len(check.STATEMENTS), 29)

    def test_each_word(self):
        for start, count in check.BLOCKS.values():
            for pc in range(start, start + count):
                code = bytearray(self.image[-4 * reader.LENGTH:])
                code[pc*4] ^= 1
                with self.subTest(pc=pc), self.assertRaises(ValueError):
                    posting.c10_blocks(code, self.model, check.BLOCKS)

    def test_descriptors(self):
        for i in check.LITERALS.keys() | check.WORDS.keys():
            image = bytearray(self.image)
            a, b = (posting.DIRECTORY + v % (1 << 56) for v in
                    unpack_from("<QQ", image, posting.DIRECTORY + 16 + 8*i))
            if i in check.LITERALS:
                image[b-33] ^= 1
                image[b-32:b] = posting.iroha_hash(image[a+7:b-32])
            else:
                image[a] ^= 1
            with self.subTest(i=i), self.assertRaises(ValueError):
                check.fragments(image, self.model)
        with self.assertRaises(ValueError):
            check.fragments(self.image, self.model.replace("some 2", "some 3"))

    def test_frame_and_result(self):
        model = check.EXIT.read_text()
        for start, count in check.EXIT_BLOCKS.values():
            for pc in range(start, start + count):
                code = bytearray(self.image[-4 * reader.LENGTH:])
                code[pc*4] ^= 1
                with self.subTest(pc=pc), self.assertRaises(ValueError):
                    posting.c10_blocks(code, model, check.EXIT_BLOCKS)
        for i in check.EXIT_WORDS:
            image = bytearray(self.image)
            descriptor, = unpack_from("<Q", image, posting.DIRECTORY + 16 + 8*i)
            image[posting.DIRECTORY + descriptor % (1 << 56)] ^= 1
            with self.subTest(literal=i), self.assertRaises(ValueError):
                check.planner(image, model)

        with self.assertRaises(ValueError):
            check.planner(self.image, model.replace("0x35 x 8", "0x35 x 5"))

    def test_body(self):
        budget, mapping = posting.sidecars(POOL, self.image)
        source = (reader.ROOT / posting.SOURCE).read_bytes()
        for name in check.FUNCTIONS:
            row = next(r for r in budget if r["function_name"] == name)
            changed = bytearray(source)
            changed[row["byte_start"]] ^= 1
            with self.subTest(fn=name), self.assertRaises(ValueError):
                check.locations(budget, mapping, changed)


if __name__ == "__main__":
    unittest.main()
