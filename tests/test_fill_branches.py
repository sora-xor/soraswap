# SPDX-License-Identifier: Apache-2.0
"""Readback of the DLMM fill heap after different length and guard histories."""

import json
from pathlib import Path
import subprocess
import unittest

from lean_test_support import build_lean_modules

FORMAL = Path(__file__).resolve().parents[1] / "formal"

PROGRAM = r"""
import Lean
import SoraSwap.GuardedRows
open SoraSwap FillBranches
open FillHeap (Heap commit consume fields init addr store)
open SwapExecution (Pool Write)

def row (n : Nat) : Write := ⟨Int.ofNat n - 7,10+n,100+n,1000+n⟩
def old : Heap := fun _ => .quantity 888
def fresh := init 16 old
def left := commit 16 (commit 16 fresh 0 (row 1)) 1 (row 2)
def right := commit 16 fresh 0 (row 3)
def short := merge 16 false 2 1 left right
def long := merge 16 true 2 1 left right

-- Different defaults make accidental access to inactive fields observable.
namespace GuardTests
open GuardedRows
def a := capture 16 2 left (fun _ => .quantity 111)
def b := capture 16 1 right (fun _ => .quantity 222)
def chosen := GuardedRows.join false a b
def pushed := publish chosen (row 4)
example : load chosen 16 0 = some (.integer (-4)) := rfl
example : load chosen 40 0 = some (.quantity 1003) := rfl
example : load chosen 48 0 = none := rfl
example : load (GuardedRows.join true a b) 48 0 = some (.integer (-5)) := rfl
example : load (stage chosen (row 4)) 16 4 = none := rfl
example : load pushed 8 0 = none := rfl
example : load pushed 17 0 = none := rfl
example : load pushed 48 0 = some (.integer (-3)) := rfl
example : load pushed 56 0 = some (.quantity 14) := rfl
example : load pushed 64 0 = some (.quantity 104) := rfl
example : load pushed 72 0 = some (.quantity 1004) := rfl
example : load pushed 80 0 = none := rfl
example : load pushed 2064 0 = none := rfl
example : decode pushed 0 = some (row 3) := rfl
example : decode pushed 1 = some (row 4) := rfl
example : decode pushed 2 = none := rfl
example : FillBuffer.load (buffer pushed) 0 2 = some [row 3,row 4] := rfl
end GuardTests

-- The payload in the dormant row looks valid. Only the selected length
-- prevents the consumer from applying this write.
example : fields 16 short 1 = some (row 2) := rfl
example : slot 16 short 1 = none := rfl
example : consume 16 short = some [row 3] := rfl
example : consume 16 long = some [row 1,row 2] := rfl
example : consume 16 (store short 16 (.raw 2)) = some [row 3,row 2] := rfl
example : consume 16 (store short (addr 16 1 0) .unused) = some [row 3] := rfl
example : consume 16 (store long (addr 16 1 0) .unused) = none := rfl
example : consume 16 (store long 24 (.raw 65)) = none := rfl

-- Later visits replace any suppressed fills, including valid-looking fees.
def tail : List Visit := [⟨false,row 4⟩,⟨true,row 5⟩,⟨false,row 6⟩]
example : (run 16 short tail).bind (consume 16) = some [row 3,row 5] := rfl
example : (run 16 long tail).bind (consume 16) = some [row 1,row 2,row 5] := rfl
example : (run 16 (merge 16 true 1 2 right left) tail).bind (consume 16) =
    some [row 3,row 5] := rfl

-- Exercise the actual rounded offer guard and the visit history together.
def venue : Pool :=
  let price := SwapArithmetic.Projection.unit
  let read (k : Int) : SwapArithmetic.Snapshot := ⟨price,by decide,5,if k = 2 then 0 else 1⟩
  ⟨⟨true,none,none,0,0,0,0,by decide⟩,read,[1,2,3],1,
    (fun k => if k < 3 then k+1 else BinIndex.last),price,by decide,0,3,by decide⟩
example : (history venue (SwapExecution.keys venue 2) 2).map Visit.append =
    [true,false,true] := rfl
example : replay venue 2 2 true 16 old = some (2,2,[⟨1,6,0,0⟩,⟨3,6,0,0⟩]) := rfl
example : replay venue 2 3 true 16 old = none := rfl

def sample (vs : List Visit) : List Int := Id.run do
  let some h := run 16 fresh vs | return []
  let some readings := consume 16 h | return [-1]
  let .raw count := h 16 | return [-2]
  let .quantity before := h 8 | return [-3]
  let .quantity beyond := h (16+FillHeap.bytes) | return [-4]
  return [Int.ofNat count,before,beyond] ++ readings.flatMap (fun w => [w.key,w.base,w.quoteReserve,w.fee])

def masks := (List.range 256).map fun mask =>
  sample ((List.range 8).map fun i => ⟨mask.testBit i,row i⟩)
def fullHistory := (List.range 64).map fun i => Visit.mk true (row i)
def casesAtLimit :=
  [sample (fullHistory ++ [⟨false,row 64⟩]),
   sample (fullHistory ++ [⟨false,row 64⟩,⟨true,row 65⟩,⟨false,row 66⟩]),
   sample ((List.replicate 70 ⟨false,row 70⟩) ++ [⟨true,row 71⟩])]

#eval IO.println (Lean.toJson (masks ++ casesAtLimit)).compress
"""


class FillBranchTests(unittest.TestCase):
    def test_unequal_lengths_and_subsequent_appends(self):
        build_lean_modules("SoraSwap.GuardedRows")
        result = subprocess.run(
            ["lake", "env", "lean", "-DwarningAsError=true", "--stdin"],
            cwd=FORMAL, input=PROGRAM, text=True, capture_output=True, timeout=90,
        )
        self.assertEqual(result.returncode, 0, (result.stdout + result.stderr)[:1800])
        rows = json.loads(result.stdout)

        def expected(indices):
            fields = [v for i in indices for v in (i - 7, 10 + i, 100 + i, 1000 + i)]
            return [len(indices), 888, 888, *fields]

        self.assertEqual(len(rows), 259)
        for mask in range(256):
            self.assertEqual(rows[mask], expected([i for i in range(8) if mask & (1 << i)]), mask)
        self.assertEqual(rows[256:], [expected(range(64)), [], expected([71])])


if __name__ == "__main__":
    unittest.main()
