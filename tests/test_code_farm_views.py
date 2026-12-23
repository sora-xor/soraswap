# SPDX-License-Identifier: Apache-2.0
"""Resolve all five public queries from the farm image and check exact disclosure."""
from pathlib import Path
import unittest

from lean_test_support import build_lean_modules
from test_code_farm_image import _farm, _table, _words
from check_asset_access import check_bundle

ROOT = Path(__file__).resolve().parents[1]
MODEL = """
import SoraSwap.CodeFarmRead
import SoraSwap.FarmPostedExamples
open SoraSwap CodeFarmViews
open FarmPostedExamples (opening)
set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 6000000

def v : FarmCustody.Venue 3 := ⟨1,10,23,1,by decide,9⟩
def s : FarmCalls.Snapshot 3 :=
  {FarmCalls.initial opening 17 with
    farm := ⟨17,51,⟨121,5,9⟩⟩
    positions := [("first",0,⟨4,101,0,19,6⟩),("second",2,⟨3,88,2,31,5⟩)]
    totals := ⟨7,7,0,100,11,2⟩}
def reads (f : CodeImage.File) (q : Query) := CodeFarmViews.read f v s (fun _ => false) q
"""


class FarmViewsTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        build_lean_modules("SoraSwap.CodeFarmRead", "SoraSwap.FarmPostedExamples")
        cls.image = MODEL + f"def farm : CodeImage.File := {_farm(_table(), _words())}\n"

    def test_global_views_and_nested_share(self):
        check_bundle(self.image + """
#guard reads farm .main == some (.returned [.integer 1])
#guard reads farm .config == some (.returned [.asset 10,.asset 23,.account 1,.quantity 9])
#guard reads farm .state == some (.returned [.integer 17,.integer 17,.integer 121,.decimal 3])
#guard CodeFarmViews.read farm v (FarmCalls.initial opening 3) (fun _ => false) .state ==
  some (.returned [.integer 3,.integer 3,.integer 0,.decimal 0])
def bad : CodeImage.File := {farm with raw := farm.raw ^^^ (1 <<< (8*farm.offset+32*619))}
#guard reads bad .state != reads farm .state && reads bad .main == reads farm .main
example {x : CodePolicy.Loaded} (ok : CodeFarmImage.Checked x)
    (state : FarmCalls.Snapshot 3) (stored : Stored) (q : Query) :
    ∃ r, CodeFarmGuards.inspect x.file (input state stored q) = some r ∧
      r.log.filter CodeFarmCarry.effect = calls q ∧
      ∀ e ∈ r.log.filter CodeFarmCarry.effect, e = .call 1152 .carry [.field (.lit 15)] ∧
        ∃ child, CodeFarmGuards.inspect x.file
          (CodeFarmCarry.input state.farm.index state.totals.stake) = some child ∧
          child.log.filter CodeFarmCarry.effect = [] := inert ok state stored q
""", ROOT / "formal")

    def test_named_views_and_absent_carry(self):
        check_bundle(self.image + """
#guard reads farm (.mirror "first") == some (.returned
  [.integer 1,.quantity 4,.quantity 19,.quantity 6,.quantity 7,.quantity 51,.quantity 11,.quantity 9])
#guard reads farm (.mirror "missing") == some (.returned
  [.integer 0,.quantity 0,.quantity 0,.quantity 0,.quantity 7,.quantity 51,.quantity 11,.quantity 9])
#guard reads farm (.debt "missing") == some (.aborted 21 1)
#guard reads farm (.debt "first") == some (.returned [.integer 101,.decimal 0])
#guard reads farm (.debt "second") == some (.returned [.integer 88,.decimal 2])
#guard ["first","second","missing"].all fun key =>
  reads farm (.debt key) == CodeFarmViews.read farm v s (fun _ => true) (.debt key)
#guard CodeFarmGuards.inspect farm (input s (fun _ => true) (.debt "first")) !=
  CodeFarmGuards.inspect farm (input s (fun _ => false) (.debt "first"))
""", ROOT / "formal")

    def test_adaptive_replies_hide_position_owners_and_payments(self):
        check_bundle(self.image + """
open CodeFarmRead (Plan collect owners)
def ask (key : String) : Plan 3 :=
  .ask (.debt key) fun response => match response with
    | some (.returned _) => .ask (.mirror key) fun _ => .done
    | _ => .done
def changed : FarmCalls.Snapshot 3 := {s with
  positions := owners (fun _ _ => 1) s.positions
  payments := [⟨.claim,2,9,fun _ _ => false⟩]
  funds := fun _ => 100}
def history (state : FarmCalls.Snapshot 3) (k : String) :=
  collect farm v state (fun _ => false) (ask k)
#guard history changed "first" == history s "first"
#guard (history s "first").length == 2 && (history changed "missing").length == 1
#guard history {s with farm := {s.farm with budget := 1}} "first" != history s "first"
#guard history {s with farm := {s.farm with budget := 1}} "missing" == history s "missing"
example {x : CodePolicy.Loaded} (ok : CodeFarmImage.Checked x) (plan : Plan 3) :
    collect x.file v s (fun _ => false) plan = collect x.file v changed (fun _ => true) plan :=
  CodeFarmRead.hidden ok v s _ _ (fun _ _ => 1) s.ledger (fun _ => 100)
    [⟨.claim,2,9,fun _ _ => false⟩] plan
example {x : CodePolicy.Loaded} (ok : CodeFarmImage.Checked x) (s t : FarmCalls.Snapshot 3)
    (a b : Stored) (key : String) :
    (∀ plan : Plan 3, CodeFarmRead.Within (· = .debt key) plan →
       collect x.file v s a plan = collect x.file v t b plan) ↔
      (position s key).map (fun p => (p.debt,p.carryDebt)) =
      (position t key).map (fun p => (p.debt,p.carryDebt)) := by
  rw [CodeFarmRead.byScope ok ok]
  simp [CodeFarmRead.Same]
""", ROOT / "formal")


if __name__ == "__main__":
    unittest.main()
