# SPDX-License-Identifier: Apache-2.0
"""One write per positive trade and a readback bounded by the live prefix."""
import subprocess
import unittest
from pathlib import Path

from lean_test_support import build_lean_modules

FORMAL = Path(__file__).resolve().parents[1] / "formal"

PROGRAM = r"""
import SoraSwap.FillBuffer
open SoraSwap FillBuffer
open SwapExecution (Pool Write)
open SwapArithmetic.Projection (unit)

-- Every nonempty bin pays exactly one unit. A gap consumes a visit
-- without consuming a record. Unwritten memory holds unrelated data.
def stale : Memory := fun _ => some ⟨-1,99,98,97⟩
def venue (dir gap : Bool) : Pool :=
  let read (k : Int) : SwapArithmetic.Snapshot :=
    let q := if gap && k == 2 then 0 else 1
    ⟨unit,by decide,if dir then 5 else q,if dir then q else 5⟩
  ⟨⟨dir,none,none,0,0,0,0,by decide⟩,read,
    (List.range 64).map (fun k => Int.ofNat (k+1)),1,
    fun k => if k = BinIndex.first then 1 else if k < 64 then k+1 else BinIndex.last,
    unit,by decide,0,64,by decide⟩

def rows (dir gap : Bool) (qty low : Nat) (requireFull : Bool) :=
  unpack (build (venue dir gap) qty low requireFull stale)

-- Check physical tuple order in each direction and skip the empty bin.
example : rows true true 2 2 true =
    some (2,2,[⟨1,6,0,0⟩,⟨3,6,0,0⟩]) := by rfl
example : rows false true 2 2 true =
    some (2,2,[⟨1,0,6,0⟩,⟨3,0,6,0⟩]) := by rfl
example : rows true false 2 3 false = none := by rfl

example (w : Write) : push ⟨64,stale⟩ w = none := full rfl w
example : read ⟨1,stale⟩ 1 = none ∧ read ⟨65,stale⟩ 64 = none := ⟨rfl,rfl⟩
example : load ⟨2,fun i => if i == 0 then stale i else none⟩ 0 2 = none := rfl

-- Check all 64 writes, the last admitted slot and both rejection
-- conditions through the executable model.
def boundary (dir gap : Bool) (qty low : Nat) (requireFull : Bool) : List Nat :=
  match rows dir gap qty low requireFull with
  | none => []
  | some (used,paid,ws) => [used,paid,ws.length,(cursor 0 ws).toNat,
      (ws.map Write.fee).sum]
#eval boundary true false 64 64 true
#eval boundary false true 64 63 false
#eval boundary false true 64 64 false
#eval boundary true false 65 0 true
#eval boundary true false 65 64 false
"""


class FillBuffer(unittest.TestCase):
    def test_writes_and_capacity(self):
        build_lean_modules("SoraSwap.FillBuffer")
        result = subprocess.run(
            ["lake", "env", "lean", "-DwarningAsError=true", "--stdin"],
            cwd=FORMAL, text=True, input=PROGRAM, capture_output=True, timeout=90,
        )
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        self.assertEqual(result.stdout.strip().splitlines(), [
            "[64, 64, 64, 64, 0]", "[63, 63, 63, 64, 0]", "[]", "[]", "[64, 64, 64, 64, 0]",
        ])


if __name__ == "__main__":
    unittest.main()
