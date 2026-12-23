# SPDX-License-Identifier: Apache-2.0
"""Compiled public cover reads, helper aborts and caller versus host disclosure."""
from pathlib import Path
import unittest

from lean_test_support import build_lean_modules
from test_code_cover_image import _cover, _table, _words
from check_asset_access import check_bundle

ROOT = Path(__file__).resolve().parents[1]
MODEL = """
import SoraSwap.CodeCoverViewsRead
import SoraSwap.CodeCoverLive
import SoraSwap.CoverPostedExamples
open SoraSwap CodeCoverViews
open CodeCoverBlocks (known)
open CoverPostedExamples (unit cfg controls issue ready paid)
set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 20000000
def sold := CodeCoverLive.append CodeCoverLive.empty 1
def before : World 3 := ⟨cfg,controls,issue,sold,⟨5,6,7,true,8,9,10,11,12,13⟩⟩
def mature := {before with state := ready}
def afterPaid := {mature with state := paid, table := CodeCoverLive.remove sold 1}
"""


class CoverViewsTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        build_lean_modules("SoraSwap.CodeCoverViewsRead", "SoraSwap.CodeCoverLive",
                           "SoraSwap.CoverPostedExamples")

    def test_frame_order_width_and_nested_abort(self):
        check_bundle(MODEL + """
open CodeCoverMachine (Cell Event)
open CodeCoverSpec (row get global)
def branches : List Branch := [.main,.count,.config,.terms,.lifecycle,.automation,.nextId,
  .reserve true,.reserve false,.window none,.window (some false),.window (some true),
  .observation true,.observation false,.schedule true,.schedule false,.state true,.state false]
#guard branches.length == 18 && (branches.map Branch.action).eraseDups.length == 12
#guard branches.all fun b => (run known b).any fun r =>
  r == spec b && (r.log.filter unsafeEffect).isEmpty && r.log.filterMap published == exposed b &&
    match r.final with
    | .returned out => out.length == b.action.width
    | .aborted t code => t == 2 && code == 19 && r.log.drop 1 == [row 5,.publish (.lit 2)]
#guard ((run known (.reserve true)).map (·.log.take 6)) ==
  some [.call 6627 .balance [],get 27,get 46,.publish (global 27),.publish (global 46),
    .cash (global 27) (global 46)]
#guard ((run known (.state false)).map (·.log)) == some ((5 :: stateKeys).map row)
#guard (run {known with balance := []} (.reserve false)).isNone
#guard (run {known with existsCheck := []} (.window none)).isNone
#guard (run {known with existsCheck := []} (.state true)).isSome
""", ROOT / "formal")

    def test_state_observation_schedule_and_push_window(self):
        check_bundle(MODEL + f"def image : CodeImage.File := {_cover(_table(), _words())}\n" + """
#guard read image mature (.state 1) == some (.returned [.integer 1,.decimal unit,
  .decimal (2*unit),.quantity (4*unit),.integer 2,.integer 2,.quantity (20*unit),
  .quantity unit,.integer 2,.integer 2,.integer 2,.quantity 0])
#guard read image afterPaid (.state 1) == some (.returned [.integer 1,.decimal unit,
  .decimal (2*unit),.quantity (4*unit),.integer 2,.integer 2,.quantity (20*unit),
  .quantity unit,.integer 3,.integer 2,.integer 2,.quantity (4*unit)])
#guard answer before (.observation 1) == .returned [.decimal 0,.integer (-1),.integer 0,.integer 0]
#guard answer mature (.observation 1) == .returned [.decimal 0,.integer 9,.integer 1,.integer 7]
#guard answer mature (.schedule 1) == .returned [.integer 5,.integer 10,.integer 2,.integer 1,.integer 1]
#guard answer afterPaid (.schedule 1) == .returned [.integer 5,.integer 10,.integer 2,.integer 1,.integer 0]
#guard answer before (.window 1) == .returned [.integer 0,.integer 0]
#guard answer mature (.window 1) == .returned [.integer 9,.integer 7209]
#guard [(-1 : Int),0,2,900].all fun i =>
  answer mature (.state i) == .returned [.integer 0,.decimal 0,.decimal 0,.quantity 0,.integer 0,
    .integer 0,.quantity 0,.quantity 0,.integer 0,.integer 0,.integer 0,.quantity 0] &&
    [Query.observation i,.schedule i,.window i].all fun q => answer mature q == .aborted 2 19
example {x : CodePolicy.Loaded} (h : CodeCoverImage.Checked x) (q : Query) :
    read x.file mature q = some (answer mature q) := returned h _ _
""", ROOT / "formal")

    def test_configuration_and_reserve_both_branches(self):
        check_bundle(MODEL + """
def publicWorld := {before with state := CoverExecution.Projection.initial CoverPostedExamples.opening, table := CodeCoverLive.empty}
#guard answer publicWorld .main == .returned [.integer 1]
#guard answer publicWorld .config == .returned [.asset 10,.account 1,.account 2,.integer 0,.integer 5,
  .integer 6,.integer 7,.integer 4,.integer 3]
#guard answer publicWorld .automation == .returned [.integer 1,.integer 6,.integer 7,.integer 4,
  .integer 0,.integer 0,.integer 0]
#guard answer publicWorld .terms == .returned [.integer 1,.integer 1000,.integer 5,.integer 20,
  .integer 2,.integer 2,.quantity unit,.integer 50]
#guard answer publicWorld .lifecycle == .returned [.integer 1,.integer 8,.integer 9,.integer 10,
  .integer 11,.integer 12,.integer 13]
#guard select publicWorld .reserve == .reserve true && select mature .reserve == .reserve false
#guard answer publicWorld .reserve == .returned [.quantity (3*unit),.quantity 0,.quantity (3*unit),
  .quantity 0,.quantity 0]
#guard answer mature .reserve == .returned [.quantity (4*unit),.quantity (4*unit),.quantity 0,
  .quantity unit,.quantity 0]
#guard answer afterPaid .reserve == .returned [.quantity 0,.quantity 0,.quantity 0,
  .quantity unit,.quantity (4*unit)]
#guard answer afterPaid .count == .returned [.integer 0]
#guard answer afterPaid .nextId == .returned [.integer 2]
""", ROOT / "formal")

    def test_owner_hidden_from_caller_visible_to_storage(self):
        check_bundle(MODEL + """
def other := CodeCoverViews.replace mature 2 (fun _ => 2) mature.state.ledger
example {x : CodePolicy.Loaded} (ok : CodeCoverImage.Checked x) (plan : Plan 3) :
    collect x.file mature plan = collect x.file other plan :=
  hidden ok mature 2 (fun _ => 2) _ rfl plan
example {x : CodePolicy.Loaded} (ok : CodeCoverImage.Checked x) :
    hostOwners x.file mature (.state 1) ≠ hostOwners x.file other (.state 1) := by
  rw [host ok,host ok]
  decide +kernel
example {x : CodePolicy.Loaded} (ok : CodeCoverImage.Checked x) :
    read x.file mature (.state 1) ≠ read x.file afterPaid (.state 1) := by
  rw [returned ok,returned ok]
  decide +kernel
example {x : CodePolicy.Loaded} (ok : CodeCoverImage.Checked x) :
    read x.file mature (.window 1) = read x.file afterPaid (.window 1) :=
  (exactView ok ok _).mpr rfl
#guard answer mature (.state 1) == answer other (.state 1)
#guard answer mature (.state 1) != answer mature (.state 2)
""", ROOT / "formal")


if __name__ == "__main__":
    unittest.main()
