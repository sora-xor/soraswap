# SPDX-License-Identifier: Apache-2.0
"""Directed cursor and forward swap planner kernel examples."""
from pathlib import Path
import sys
import unittest

from lean_test_support import build_lean_modules

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
from check_asset_access import check_bundle

CURSOR = """
import SoraSwap.CodeBinCursor
import SoraSwap.CodeBinExample
open SoraSwap
open CodeBinCursor (cursor direct)
open CodeBinExample (pool limited strict valid observe)
open CodeBinWalk (Trace stop)
open SwapExecution (Pool)
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000
set_option Elab.async false
"""

MODEL = "import SoraSwap.CodeBinForward\n" + CURSOR + """
open CodeBinForward (simulate run loop)
"""

ANCHORS = """
-- Absent active bin with a successor, and absent active bin after the last live bin.
def retired : Pool := {pool with active := -1, step := fun k => if k = -1 then 0 else pool.step k}
def exhausted : Pool := {pool with active := 3}
theorem retiredValid : BinIndex.Valid retired.ids retired.active retired.step := by
  refine ⟨valid.cap,valid.unique,valid.bounded,by unfold BinIndex.InRange; decide,?_⟩
  intro k hk
  simp [retired,pool] at hk
  rcases hk with rfl | (rfl | rfl | rfl) | rfl <;>
    simp [retired,pool,BinIndex.Link,CodeBinExample.next,BinIndex.first,BinIndex.last]

theorem exhaustedValid : BinIndex.Valid exhausted.ids exhausted.active exhausted.step := by
  refine ⟨valid.cap,valid.unique,valid.bounded,by unfold BinIndex.InRange; decide,?_⟩
  intro k hk
  simp [exhausted,pool] at hk
  rcases hk with rfl | (rfl | rfl | rfl) | rfl <;>
    simp [exhausted,pool,BinIndex.Link,CodeBinExample.next,BinIndex.first,BinIndex.last]
"""

CAPACITY = """
-- Constant synthetic prices isolate the list and visit bounds from the price cache.
def ids (n : Nat) := (List.range n).map Int.ofNat
def deep : Pool := {pool with
  ids := ids 64
  step := fun k => if k = BinIndex.first then 0 else if k < 63 then k+1 else BinIndex.last
  cfg := {pool.cfg with fee := 0, minQuote := 0, valid := by decide}
  read := fun _ => ⟨BinPrice.scale,by decide,1,1⟩
  limit := 64
  bounds := by decide}
def previous (n : Nat) : Trace :=
  ⟨ids n,⟨1,n,n,0⟩,(ids n).map fun k => ⟨k,2,0,0⟩⟩
def size (t : Trace) := (t.visits.length,t.changes.length,t.plan.remaining,t.plan.output)
"""


class BinForwardTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        build_lean_modules("SoraSwap.CodeBinForward", "SoraSwap.CodeBinExample")

    def test_direct_cursor(self):
        check_bundle(CURSOR + ANCHORS + """
example : direct pool 64 (cursor pool) = BinIndex.candidates pool.ids pool.active pool.step :=
  CodeBinCursor.candidates valid
example : direct retired 2 (cursor retired) = [0,1] := by
  rw [CodeBinCursor.initialSegment retiredValid 2 (by decide)]
  decide +kernel
example : direct retired 3 (cursor retired) = [0,1,2] ∧
    direct exhausted 1 (cursor exhausted) = [] ∧ cursor exhausted = BinIndex.last := by
  decide +kernel
example (q m : Nat) (full : Bool) : SwapExecution.execute exhausted q m full = none := by
  exact (CodeBinCursor.outOfRange exhaustedValid (by decide)).2.2.2 q m full
example (q : Nat) :
    SwapExecution.scan retired retired.limit (direct retired retired.limit (cursor retired)) q =
      SwapExecution.keys retired q := CodeBinCursor.visited retiredValid q
""", ROOT / "formal")

    def test_ordered_fills(self):
        check_bundle(MODEL + """
example : (simulate pool 300).map observe =
    some ([0,1],0,297,3,278,[(0,199,10,1),(1,278,221,2)]) := by rfl
example : (simulate limited 300).map observe =
    some ([0,1],70,227,3,215,[(0,199,10,1),(1,208,284,2)]) := by rfl
example : run pool 300 278 true = some (300,278) ∧ run pool 300 279 true = none ∧
    run limited 300 215 false = some (230,215) ∧ run limited 300 215 true = none ∧
    run strict 300 99 false = some (100,99) ∧ run strict 300 99 true = none := by
  decide +kernel
-- Zero input fails before traversal. A positive dust input makes a visit but no trade.
example : (simulate pool 0).isNone ∧ run pool 1 0 false = none ∧
    (simulate pool 1).map (fun t => (t.visits,t.plan.remaining,t.changes.length)) =
      some ([0],1,0) := by decide +kernel
def coarser := {pool with cfg := {pool.cfg with baseScale := some 27}}
example : (simulate coarser 301).isNone ∧ (simulate coarser 300).isSome := by decide +kernel
""", ROOT / "formal")

    def test_absent_invalid_and_final_cursor(self):
        check_bundle(MODEL + ANCHORS + """
example : run retired 300 278 true = some (300,278) ∧ (simulate exhausted 300).isNone ∧
    run exhausted 300 0 false = none := by decide +kernel

-- A sentinel after a live bin stops successfully. Here the visit budget still has space.
def spare : Pool := {pool with limit := 4,bounds := by decide}
example : (simulate spare 1200).map observe =
    some ([0,1,2],188,1001,11,879,[(0,199,10,1),(1,510,10,5),(2,552,10,5)]) := by rfl
example : run spare 1200 879 false = some (1012,879) ∧ run spare 1200 879 true = none := by
  decide +kernel

-- A corrupt in-range link fails before reading its phantom reserves.
def broken : Pool := {pool with step := fun _ => 7}
def outside : Pool := {retired with step := fun _ => -200002}
example : (simulate broken 300).isNone ∧ (simulate outside 300).isNone ∧
    (loop pool 100 2 7 (stop 100)).isNone ∧ (loop pool 100 2 0 (stop 101)).isNone := by
  decide +kernel
""", ROOT / "formal")

    def test_empty_visits_and_fuel(self):
        check_bundle(MODEL + """
def oneVisit : Pool := {pool with limit := 1,bounds := by decide}
def dry : Pool := {oneVisit with cfg := {oneVisit.cfg with minQuote := 109}}
example : run oneVisit 300 99 false = some (100,99) ∧ run oneVisit 300 99 true = none ∧
    run dry 300 0 false = none := by decide +kernel
example : (simulate dry 300).map observe = some ([0],300,0,0,0,[]) := by rfl
example : (loop pool 300 0 0 (stop 300)).map observe = some ([],300,0,0,0,[]) := by rfl
example : (loop pool 300 1 0 (stop 300)).map observe =
    some ([0],200,99,1,99,[(0,199,10,1)]) := by rfl
""", ROOT / "formal")

    def test_fill_capacity(self):
        check_bundle(MODEL + CAPACITY + """
-- Appending the last available write succeeds and preserves the full order.
example : (loop deep 64 1 63 (previous 63)).map size = some (64,64,0,64) := by decide +kernel
example : (loop deep 64 1 63 (previous 63)).map (fun t => t.changes.map SwapExecution.Write.key)
    = some (ids 64) := by decide +kernel
-- A spent visit budget stops first. An inconsistent full array cannot accept another write.
def corrupt := {previous 64 with visits := ids 63}
example : (loop deep 65 1 63 (previous 64)).map size = some (64,64,1,64) ∧
    (loop deep 65 1 63 corrupt).isNone := by decide +kernel
example : (simulate deep 64).map (fun t => (size t,t.visits,t.changes.map SwapExecution.Write.key))
    = some ((64,64,0,64),ids 64,ids 64) := by decide +kernel
""", ROOT / "formal")
