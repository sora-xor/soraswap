# SPDX-License-Identifier: Apache-2.0
"""Typed planner snapshots and isolation under synthetic inactive state."""
from pathlib import Path
import sys
import unittest

from lean_test_support import build_lean_modules

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
from check_asset_access import check_bundle

MODEL = """
import SoraSwap.CodePlanSnapshot
import SoraSwap.CodePlanIsolation
import SoraSwap.CodeBinExample
open SoraSwap
open CodeBinExample (pool valid observe)
open CodePlanSnapshot
open SwapExecution (Pool)
open CodePoolBundle (Checked)
open CodePolicy (Loaded)
set_option Elab.async false
set_option maxRecDepth 32000
set_option maxHeartbeats 10000000

-- The three live keys in physical coordinates are 0, -1 and -2.
-- The retired anchor at 1 points to 0. Key 9 is never reachable.
def host (stale : Bool) : Host where
  asset := fun slot => if slot = 58 then 6 else if slot = 60 then 9 else 0
  definition := fun asset => if asset = 6 ∨ asset = 9 then some none else none
  price := fun id =>
    if id = 0 then some BinPrice.scale
    else if id = -1 then some 9090909090909090909090909090
    else if id = -2 then some 8264462809917355371900826446
    else if id = 9 ∧ stale then some 17 else none
  reserves := fun slot id =>
    if id = 0 then some (if slot = 18 then 100 else 109)
    else if id = -1 ∨ id = -2 then some (if slot = 18 then 80 else 400)
    else if stale then some 733 else none
  links := fun slot id =>
    if slot = 25 ∧ (id = 1 ∨ id = 0 ∨ id = -1) then some (id-1)
    else if id = 9 ∧ stale then some 8 else none

theorem matchesPool (stale : Bool) : Matches (host stale) pool := by
  refine ⟨rfl,rfl,by cases stale <;> decide,?_,?_,?_⟩
  · intro k live
    simp [pool] at live
    rcases live with rfl | rfl | rfl <;> rfl
  · intro k live
    simp [pool] at live
    rcases live with rfl | rfl | rfl <;> exact ⟨rfl,rfl⟩
  · intro k live
    simp [pool] at live
    rcases live with (rfl | rfl | rfl) | rfl <;> rfl

theorem permitted (f : CodeImage.File) (p : Pool) (h : Host) :
    (load f p h).isSome = ready f p h := by
  rw [load]
  cases ready f p h <;> rfl
"""

GUARDS = """
  simp only [permitted,ready,row,move,CodePlanHelper.digits image.planner,
    CodePlanHelper.reserves image.planner,CodePlanHelper.next image.planner]
  decide +kernel
"""


class PlanSnapshotTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        build_lean_modules("SoraSwap.CodePlanSnapshot", "SoraSwap.CodePlanIsolation",
                           "SoraSwap.CodeBinExample")

    def test_prices_reserves_and_physical_links(self):
        check_bundle(MODEL + """
def fields (r : SwapArithmetic.Snapshot) := (r.price,r.base,r.quoteReserve)
def changed : Host := {host false with
  reserves := fun slot _ => if slot = 18 then none else some 201}
def ascending : Host := {host false with
  links := fun slot id => if slot = 26 ∧ id = -1 then some 2 else none}

example {x : Loaded} (image : Checked x) :
    (row x.file true (host false) 1).map fields = some (9090909090909090909090909090,80,400) ∧
    (row x.file false (host false) 1).isNone ∧
    (row x.file false changed (-1)).map fields = some (9090909090909090909090909090,0,201) ∧
    move x.file true (host false) 1 = some 2 ∧
    move x.file true (host false) 2 = some BinIndex.last ∧
    move x.file false ascending (-1) = some 2 ∧
    move x.file false ascending 2 = some BinIndex.last := by
  simp only [row,move,CodePlanHelper.reserves image.planner,CodePlanHelper.next image.planner]
  decide +kernel
-- A valid replacement reserve comes from storage, even when it differs from the model.
example {x : Loaded} (image : Checked x) :
    (load x.file pool changed).map (fun t => ((t.read 0).base,(t.read 0).quoteReserve)) =
      some (0,201) := by
  have ok : ready x.file pool changed = true := by
    simp only [ready,row,move,CodePlanHelper.digits image.planner,
      CodePlanHelper.reserves image.planner,CodePlanHelper.next image.planner]
    decide +kernel
  rw [load,ite_eq_left ok]
  simp only [Option.map_some,row,CodePlanHelper.reserves image.planner]
  decide +kernel
""", ROOT / "formal")

    def test_definition_and_index_refusals(self):
        check_bundle(MODEL + """
def missingBase := {host false with definition := fun a => if a = 6 then none else some none}
def missingQuote := {host false with definition := fun a => if a = 9 then none else some none}
def explicit := {host false with definition := fun _ => some (some 28)}
def coarse := {host false with definition := fun a => if a = 9 then some (some 27) else some none}
def lost := {host false with price := fun k => if k = -2 then none else (host false).price k}
def zero := {host false with price := fun k => if k = -1 then some 0 else (host false).price k}
def selfLink := {host false with links := fun _ id => some id}
def wrongWay := {host false with links := fun _ id => some (id+1)}
example {x : Loaded} (image : Checked x) :
    (load x.file pool (host false)).isSome = true ∧
    (load x.file pool explicit).isSome = true ∧
    (load x.file pool missingBase).isSome = false ∧
    (load x.file pool missingQuote).isSome = false ∧
    (load x.file pool coarse).isSome = false ∧
    (load x.file pool lost).isSome = false ∧
    (load x.file pool zero).isSome = false ∧
    (load x.file pool selfLink).isSome = false ∧
    (load x.file pool wrongWay).isSome = false := by
""" + GUARDS, ROOT / "formal")

    def test_retired_active_anchor(self):
        check_bundle(MODEL + """
def retired : Pool := {pool with active := -1,step := fun k => if k = -1 then 0 else pool.step k}
def phantom := {host false with price := fun k => if k = 1 then some 1 else (host false).price k}
def cyclic : Host := {host false with
  links := fun slot k => if k = 1 then some 1 else (host false).links slot k}
example {x : Loaded} (image : Checked x) :
    (load x.file retired (host false)).isSome = true ∧
    (load x.file retired phantom).isSome = false ∧
    (load x.file retired cyclic).isSome = false := by
""" + GUARDS + """
-- A retired anchor selects the initial fallback and still controls the first cursor.
example {x : Loaded} {t : Pool} (image : Checked x) (ok : load x.file retired (host false) = some t) :
    t.step (-1) = 0 := by
  have atAnchor := (checked ok).2.2.2.2 (-1) (.inr rfl)
  have found : move x.file true (host false) (-1) = some 0 := by
    rw [move,CodePlanHelper.next image.planner]
    rfl
  exact Option.some.inj (atAnchor.symm.trans found)
example (bogus : SwapArithmetic.Snapshot) :
    ({retired with read := fun k => if k = -1 then bogus else retired.read k} : Pool).start =
      retired.initial := by
  rw [CodePlanIsolation.opening (p := retired) (by
    intro k live
    simp [retired,pool] at live
    rcases live with rfl | rfl | rfl <;> rfl)]
  rfl
""", ROOT / "formal")

    def test_inactive_state_isolation(self):
        check_bundle(MODEL + """
def run (f : CodeImage.File) (stale : Bool) (q m : Nat) (full : Bool) (old : FillHeap.Heap) :=
  (load f pool (host stale)).bind fun p => CodePlanExecution.plan f p 8 q m full old

example {x : Loaded} (image : Checked x) (q m : Nat) (full : Bool) (old : FillHeap.Heap) :
    run x.file true q m full old = run x.file false q m full old := by
  obtain ⟨_,_,yes,prices,links⟩ := loaded image valid (matchesPool true)
  obtain ⟨_,_,no,other,next⟩ := loaded image valid (matchesPool false)
  have region : FillHeap.Allocated 8 := by unfold FillHeap.Allocated; decide
  rw [run,run,yes,no,Option.bind_some,Option.bind_some,
    CodePlanIsolation.independent prices links image region,
    CodePlanIsolation.independent other next image region]

example {x : Loaded} (image : Checked x) (stale : Bool) :
    ((load x.file pool (host stale)).bind fun p => CodeBinForward.simulate p 300).map observe =
      some ([0,1],0,297,3,278,[(0,199,10,1),(1,278,221,2)]) := by
  obtain ⟨_,_,yes,prices,links⟩ := loaded image valid (matchesPool stale)
  rw [yes,Option.bind_some,CodePlanIsolation.simulated prices links]
  rfl

-- The unreachable rows and links really differ, before the planner masks them.
example {x : Loaded} (image : Checked x) :
    (row x.file true (host false) (-9)).isNone ∧
    (row x.file true (host true) (-9)).map SwapArithmetic.Snapshot.base = some 733 ∧
    move x.file true (host true) (-9) = some (-8) ∧
    move x.file true (host false) (-9) = some BinIndex.last := by
  simp only [row,move,CodePlanHelper.reserves image.planner,CodePlanHelper.next image.planner]
  decide +kernel
""", ROOT / "formal")
