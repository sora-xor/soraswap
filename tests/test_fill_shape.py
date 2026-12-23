# SPDX-License-Identifier: Apache-2.0
"""Check the private DLMM list observer and malformed store sequences."""

import json
from pathlib import Path
import subprocess
import unittest

from lean_test_support import build_lean_modules

FORMAL = Path(__file__).resolve().parents[1] / "formal"
PROGRAM = r"""
import Lean
import SoraSwap.FillShape
open SoraSwap FillShape
open FillHeap (Heap init consume)
open SwapExecution (Pool Write)
def w : Write := ⟨-2,11,20,7⟩
def stores := writes 16 0 w
def stale : Heap := fun _ => .quantity 1234
def first := init 16 stale
def next := applyStores first stores
example : check 16 0 stores = some w := rfl
example : consume 16 next = some [w] := rfl
example : observe 16 next = some 1 := rfl
example : observe 16 (FillHeap.store next 24 (.raw 63)) = none := rfl
example : observe 16 (FillHeap.store next 16 (.raw 65)) = none := rfl
example : check 16 0 (stores.take 4) = none := rfl
example : check 16 0 (stores.reverse) = none := rfl
example : check 16 0 (stores ++ [(16,.raw 1)]) = none := rfl
example : check 16 0 (stores.set 0 (32,.quantity 2)) = none := rfl
example : check 16 0 (stores.set 3 (56,.integer 7)) = none := rfl
example : check 16 0 (stores.set 4 (16,.raw 2)) = none := rfl
example : check 16 0 (stores.set 4 (24,.raw 1)) = none := rfl
example : check 16 1 stores = none := rfl
example : check 16 64 (writes 16 64 w) = none := rfl

def venue : Pool :=
  let price := SwapArithmetic.Projection.unit
  let read (k : Int) : SwapArithmetic.Snapshot := ⟨price,by decide,5,if k = 2 then 0 else 1⟩
  ⟨⟨true,none,none,0,0,0,0,by decide⟩,read,[1,2,3],1,
    (fun k => if k < 3 then k+1 else BinIndex.last),price,by decide,0,3,by decide⟩
example : FillShape.quote venue 2 2 true [true,false,true] = some 2 := rfl
example : FillShape.quote venue 2 3 true [true,false,true] = none := rfl
example : FillShape.quote venue 3 1 true [true,false,true] = none := rfl
example : FillShape.quote venue 3 1 false [true,false,true] = some 2 := rfl

def sample (i : Nat) :=
  let base := 2^64 - FillHeap.bytes
  let ops := writes base i w
  [ (check base i ops).isSome,
    (check base i (ops.set 0 (base + 32*i + 24,.integer (-2)))).isSome,
    (check base i (ops.set 1 (base + 32*i + 16,.quantity 11))).isSome,
    (check base i (ops.set 2 (base + 32*i + 32 + 8,.quantity 20))).isSome,
    (check base i (ops.set 3 (base + 32*i + 40 + 1,.quantity 7))).isSome ]

def levels : Count := FillShape.compile (.select 0 (.known 58) (.known 1)) (List.range 8)
#eval IO.println (Lean.toJson ((List.range 66).map sample,upper levels,
  (List.range 256).map fun m => FillShape.eval (m.testBit ·) levels)).compress
"""


class FillShapeTests(unittest.TestCase):
    def test_header_only_projection_and_address_rejections(self):
        build_lean_modules("SoraSwap.FillShape")
        result = subprocess.run(
            ["lake", "env", "lean", "-DwarningAsError=true", "--stdin"],
            cwd=FORMAL, input=PROGRAM, text=True, capture_output=True, timeout=90,
        )
        self.assertEqual(result.returncode, 0, (result.stdout + result.stderr)[:1800])
        samples, (bound, counts) = json.loads(result.stdout)
        self.assertEqual(samples, [[i < 64, False, False, False, False] for i in range(66)])
        self.assertEqual(bound, 66)
        self.assertEqual(counts, [(58 if m & 1 else 1) + m.bit_count() for m in range(256)])


if __name__ == "__main__":
    unittest.main()
