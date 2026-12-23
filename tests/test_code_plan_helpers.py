# SPDX-License-Identifier: Apache-2.0
"""Kernel regressions for interpreted DLMM calls, planner control and fill stores."""
from pathlib import Path
import sys
import unittest

from lean_test_support import build_lean_modules

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
from check_asset_access import check_bundle

MODEL = """
import SoraSwap.CodePlanHelper
import SoraSwap.CodePlanLoop
import SoraSwap.CodeBinExample
open SoraSwap
open CodeBinExample (pool valid limited)
open CodePlanHeap (produce)
open CodeBinWalk (stop)
open FillHeap (Heap Allocated addr)
set_option Elab.async false
set_option maxRecDepth 32000
set_option maxHeartbeats 10000000
"""

HEAP = """
def edge := 2^64 - FillHeap.bytes
def dirty : Heap := fun i => if i = edge then .raw 64 else .quantity 733
theorem region : Allocated edge := by unfold Allocated; decide +kernel
def rows : List SwapExecution.Write := [⟨0,199,10,1⟩,⟨1,278,221,2⟩]
def written := produce edge dirty rows
"""


class PlanHelpersTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        build_lean_modules("SoraSwap.CodePlanHelper", "SoraSwap.CodePlanLoop", "SoraSwap.CodeBinExample")

    def test_links_direction_and_missing_values(self):
        check_bundle(MODEL + """
open CodePlanHelper
def links : Links := fun i k =>
  if k = 0 then (if i = 25 then some (-1) else some 1)
  else if k = 7 then some 7 else none
def balances : Reserves := fun i k =>
  if k = -1 then (if i = 18 then some 80 else some 400) else none

example {f : CodeImage.File} (image : CodePlanImage.Verified f) :
    adjacent f links true 0 = some (-1) ∧ adjacent f links false 0 = some 1 ∧
    adjacent f links true (-2) = some (-200001) ∧ adjacent f links false 2 = some 200001 ∧
    adjacent f links true 7 = none ∧ adjacent f links false 7 = none ∧
    distance f (-200001) = some 200001 ∧ distance f 0 = some 0 := by
  simp only [next image,magnitude image]
  decide +kernel
example {f : CodeImage.File} (image : CodePlanImage.Verified f) :
    adjacent f links true 0 = some (-1) :=
  directed image links pool valid 0 (by decide) rfl
example {f : CodeImage.File} (image : CodePlanImage.Verified f) :
    reserve f balances true (-1) = some 80 ∧ reserve f balances false (-1) = some 400 ∧
    reserve f balances true 1 = some 0 ∧ reserve f balances false 1 = some 0 := by
  simp only [reserves image]
  decide +kernel

-- The actual getter reads only its indexed path. An invalid link traps
-- with the index error before accessing any reserve or price.
def code := CodePlanFetch.select CodePlanBlocks.callees.reverse
example : execute code (.adjacent true true false) = some (.error 12,[25]) ∧
    execute code (.adjacent false false true) = some (.success (.lit 29),[26]) ∧
    execute code (.reserve false false) = some (.success (.lit 37),[20]) := by decide +kernel
example : execute (fun pc => if pc = 1005 then some 0x3450001a else code pc)
    (.adjacent true true true) = none := by decide +kernel
""", ROOT / "formal")

    def test_definition_and_arithmetic(self):
        check_bundle(MODEL + """
open CodePlanHelper
example {x : CodePolicy.Loaded} (image : CodePoolBundle.Checked x) :
    precision x.file none = none ∧ precision x.file (some none) = some 28 ∧
    precision x.file (some (some 0)) = some 0 ∧
    rounded x.file 129 (some 27) = some 120 ∧
    available x.file 219 10 (some 26) = some 200 ∧
    available x.file 10 10 none = some 0 ∧ available x.file 9 10 none = some 0 ∧
    CodePoolInverse.dispatch x.file 2991 [300,pool.cfg.fee] = some 297 ∧
    CodePoolInverse.feeCall x.file 3025 [pool.cfg.fee] = some (990000 * 10^22) ∧
    CodePoolInverse.dispatch x.file 3731 [300,230] = some 230 := by
  have calls := verified image
  simp only [calls.precision,calls.floor,calls.available,calls.adjusted,calls.multiplier,calls.least]
  decide +kernel
def code := CodePlanFetch.select CodePlanBlocks.callees.reverse
example : execute code (.definition false false) = some (.error 41,[3]) ∧
    execute code (.definition true false) = some (.success (.lit 41),[3]) ∧
    execute code (.definition true true) = some (.success .scale,[3]) := by decide +kernel
-- A changed floor mode also invalidates the nested available-output call.
def wrong (pc : Nat) := if pc = 3184 then some 0x20480003 else code pc
example : execute wrong .floor = none ∧ execute wrong (.available false) = none ∧
    execute wrong (.available true) = some (.success (.lit 37),[]) := by decide +kernel
""", ROOT / "formal")

    def test_ordered_writes_and_capacity(self):
        check_bundle(MODEL + HEAP + """
open CodePlanHeap (stores payload)
example : (stores 8 0 rows).map Prod.fst = [24,32,40,48,8,56,64,72,80,8] ∧
    payload 8 (stores 8 0 rows) = [24,32,40,48,56,64,72,80] := by decide +kernel
example : written edge = .raw 2 ∧ written (edge+8) = .raw 64 ∧
    (FillReader.reads edge 1).map written =
      [.integer 1,.quantity 278,.quantity 221,.quantity 2] ∧
    written (edge-8) = .quantity 733 ∧ written (addr edge 2 0) = .quantity 733 := by
  decide +kernel
example (old : Heap) :
    (FillReader.reads edge 0).map written = (FillReader.reads 8 0).map (produce 8 old rows) := by
  have a := CodePlanHeap.produced (ws := rows) region dirty (by decide)
  have b := CodePlanHeap.produced (b := 8) (ws := rows) (by unfold Allocated; decide) old (by decide)
  exact (CodePlanHeap.independent a.rep b.rep).2.2 0 (by decide)

def trade : FillPublish.Candidate := ⟨1,200,179,200,99⟩
example (n : Nat) (before : n ≤ 4) :
    ∃ t, ((FillPush.writes pool.cfg.baseInput).take n).foldlM
      (FillPublish.write pool trade edge 2) written = some t ∧
      t edge = .raw 2 ∧ t (edge+8) = .raw 64 ∧
      ∀ k, k < 2 → (FillReader.reads edge k).map t = (FillReader.reads edge k).map written := by
  have rep := (CodePlanHeap.produced (ws := rows) region dirty (by decide)).rep
  exact (CodePlanWrites.unpublished pool trade rep (by decide) (by decide) n before).2
def full := List.replicate 64 (SwapExecution.Write.mk 0 17 23 1)
example : FillPublish.step pool trade edge (produce edge dirty full) = none ∧
    FillPublish.step pool {trade with out := 0} edge (produce edge dirty full) =
      some (200,99,produce edge dirty full) := by
  have rep := (CodePlanHeap.produced (ws := full) region dirty (by decide)).rep
  exact ⟨(CodePlanWrites.full (x := trade) pool rep (by decide) (by decide)).2.2,
    (CodePlanWrites.skipped (x := {trade with out := 0}) pool rep (by decide)).2⟩
""", ROOT / "formal")

    def test_control_and_forward_heap(self):
        check_bundle(MODEL + HEAP + """
open CodePlanControl
open CodePlanFetch (entry visit sidesAt tail)
example : opening entry true false true true = some (.reject 36) ∧
    opening entry false true false false = some (.reject 13) ∧
    opening entry true true false true = some .allocate ∧
    inspect visit true false false false false = some (.reject 12) ∧
    inspect visit true true true true true = some .finish ∧
    liquidity sidesAt true false true = some .dry ∧
    liquidity sidesAt false true true = some .price ∧
    advance tail false false false false = some .continueLoop ∧
    advance tail false true false false = some .finish := by
  simp only [beginPath,guardPath,caps,advanced]
  decide +kernel

def summary (z : CodeBinWalk.Trace × Heap) :=
  (z.1.visits,z.1.plan.remaining,z.1.plan.output,z.2 edge,(FillReader.reads edge 1).map z.2)
example {x : CodePolicy.Loaded} (image : CodePoolBundle.Checked x) :
    (CodePlanLoop.loop x.file pool edge 300 3 0 (stop 300)
      (produce edge dirty (stop 300).changes)).map summary =
      some ([0,1],0,278,.raw 2,[.integer 1,.quantity 278,.quantity 221,.quantity 2]) ∧
    (CodePlanLoop.loop x.file limited edge 300 3 0 (stop 300)
      (produce edge dirty (stop 300).changes)).map summary =
      some ([0,1],70,215,.raw 2,[.integer 1,.quantity 208,.quantity 284,.quantity 2]) ∧
    (CodePlanLoop.loop x.file pool edge 300 3 7 (stop 300)
      (produce edge dirty (stop 300).changes)).isNone := by
  constructor
  · rw [CodePlanLoop.agrees image region pool dirty 300 3 0 (stop 300) (by decide)
          (by unfold CodePlanDecisions.done; decide)]
    decide +kernel
  constructor
  · rw [CodePlanLoop.agrees image region limited dirty 300 3 0 (stop 300) (by decide)
          (by unfold CodePlanDecisions.done; decide)]
    decide +kernel
  · rw [CodePlanLoop.agrees image region pool dirty 300 3 7 (stop 300) (by decide)
          (by unfold CodePlanDecisions.done; decide)]
    decide +kernel
""", ROOT / "formal")
