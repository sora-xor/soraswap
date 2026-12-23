# SPDX-License-Identifier: Apache-2.0
"""Compare both oriented DLMM link maps with sorted sets through membership changes."""
import json
from pathlib import Path
import random
import subprocess
import sys
import unittest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
import check_bin_cache as proof
from lean_test_support import build_lean_modules


PROGRAM = """
import SoraSwap.BinCache
open SoraSwap.BinCache SoraSwap.BinCache.Projection
def applyChange (pool : Pool) (op : Nat × Int) : Option Pool :=
  match op.1 with
  | 0 => ensure pool op.2
  | 1 => retire pool op.2
  | _ => if (pool.cache op.2).isSome then some {pool with active := op.2} else none

def rows (s : Pool) : List (Nat × Int) → List (List Int)
  | [] => []
  | op :: ops =>
    let result := applyChange s op
    let t := result.getD s
    [if result.isSome then 1 else 0, t.count, t.active, start t, t.fallback,
     t.next (-200001), -t.back (-200001), t.next t.active, -t.back (-t.active),
     (t.cache op.2).getD 0] :: rows t ops

#eval (init 0 1).map (fun s => rows s INPUT) |>.getD []
"""


def price(k):
    unit = 10**28
    n, p, f = abs(k), unit, 1_000_001 * 10**22
    while n:
        if n % 2:
            p = p * f // unit
        f = f * f // unit
        n //= 2
    return unit * unit // p if k < 0 else p


def reference(ops):
    active, fallback, ids = 0, price(0), set()
    for op, k in ops:
        ok = k in ids
        if op == 0:
            if len(ids) < 64 and abs(k) <= 200_000:
                ids.add(k)
                ok = True
        elif op == 1 and ok:
            if k == active:
                fallback = price(k)
            ids.remove(k)
        elif op == 2 and ok:
            active = k
        yield [int(ok), len(ids), active, price(active), fallback,
               min(ids, default=200_001), max(ids, default=-200_001),
               min((x for x in ids if x > active), default=200_001),
               max((x for x in ids if x < active), default=-200_001),
               price(k) if k in ids else 0]


class BinCache(unittest.TestCase):
    def test_sorted_set(self):
        ops = [(0, k) for k in (-200_000, 200_000, -2, 2, 0)]
        # Retire an active nonzero price. Reinsert on both sides, delete
        # its new neighbors and move the cursor as the book becomes empty.
        ops += [(2, -2), (1, -2), (0, -3), (0, -1), (1, -3), (1, -1), (0, -2),
                (1, 0), (1, 2), (1, -200_000), (1, 200_000), (1, -2), (1, -2),
                (0, -200_001), (0, 200_001)]
        keys = list(range(-32, 32))
        rng = random.Random(1900)
        rng.shuffle(keys)
        ops += [(0, k) for k in keys]
        # At capacity a new price fails and an existing one succeeds.
        ops += [(0, 80), (0, 5), (2, 5), (1, 5), (0, 80), (1, 80)]
        rng.shuffle(keys)
        ops += [(1, k) for k in keys]
        inputs = "[" + ", ".join(f"({op}, {k})" for op, k in ops) + "]"
        build_lean_modules("SoraSwap.BinCache")
        result = subprocess.run(["lake", "env", "lean", "-DwarningAsError=true", "--stdin"],
                                cwd=ROOT / "formal", input=PROGRAM.replace("INPUT", inputs),
                                text=True, capture_output=True)
        self.assertEqual(result.returncode, 0, result.stderr + result.stdout[:1000])
        for i, (actual, expected) in enumerate(zip(json.loads(result.stdout), reference(ops), strict=True)):
            self.assertEqual(actual, expected, f"operation {i} {ops[i]}")

    def test_source(self):
        source, model = proof.POOL.read_text(), proof.MODEL.read_text()
        proof.check(source, model)
        for old, new in (
                ("FirstIndexedBin = active_bin;", "FirstIndexedBin = 0;"),
                ("IndexedBinCount + reserved < 64", "IndexedBinCount < 64"),
                ("NextIndexedBin.remove(bin_id);", ""),
                ("adjacent_bin(next, 0)", "adjacent_bin(next, 1)"),
                ("PreviousIndexedBin[next] = bin_id;", "PreviousIndexedBin[next] = next;"),
                ("if next >= bin_id", "if next > bin_id"),
                ("if right <= 200_000", "if right < 200_000"),
                ("if id == ActiveBin", "if id != ActiveBin"),
                ("InitialPrice = BinPrice.get(id)", "InitialPrice = BinPrice.get(0)"),
                ("adjacent_bin(ActiveBin, 0) == id", "adjacent_bin(ActiveBin, 0) != id"),
                ("IndexedBinCount - 1", "IndexedBinCount + 1"),
                ("ensure_bin_indexed(bin_id);", ""),
                ("retire_bin(bin_id);", "retire_bin(ActiveBin);"),
                ("renounce_admin_impl();", "renounce_admin_impl(); BinPrice.remove(ActiveBin);"),
                ("renounce_admin_impl();", "renounce_admin_impl(); InitialPrice = 1.0;")):
            with self.subTest(old=old, new=new):
                changed = source.replace(old, new, 1)
                self.assertNotEqual(changed, source)
                with self.assertRaises(ValueError):
                    proof.check(changed, model)

    def test_projection(self):
        source, model = proof.POOL.read_text(), proof.MODEL.read_text()
        for old, new in (("s.count + held s y ≥ 64", "s.count ≥ 64"), ("y < linked", "y ≤ linked"),
                         ("q ≤ y", "q < y"), ("then price else", "then 0 else"),
                         ("(fun _ k => orient", "(fun k _ => orient")):
            with self.subTest(old=old), self.assertRaises(ValueError):
                proof.check(source, model.replace(old, new, 1))
