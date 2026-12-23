# SPDX-License-Identifier: Apache-2.0
"""Referral public fields, lookup traces and adaptive queries."""
from pathlib import Path
import unittest

from lean_test_support import build_lean_modules
from test_code_referral_image import _referral, _table, _words
from check_asset_access import check_bundle

ROOT = Path(__file__).resolve().parents[1]
MODEL = """
import SoraSwap.CodeReferralRead
open SoraSwap CodeReferralRead
open CodeReferralSelect (base Frame)
open CodeReferralDecode (inspect writes packets parse)
set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 20000000

def cfg : ReferralExecution.Config 4 := ⟨10,1,300,6500,3500,100⟩
def book (child parent : Fin 4) : ReferralExecution.Book 4 3 := fun i =>
  if i = 0 then ⟨some child,some 1,100,1000,900,2⟩
  else if i = 1 then ⟨some parent,none,400,800,400,1⟩
  else ReferralExecution.blank
def exampleFrame := base (some 26) cfg (book 3 2) 0 0 .mirror
"""


def _model():
    return MODEL + f"def file : CodeImage.File := {_referral(_table(), _words())}\n"


class ReferralReadTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        build_lean_modules("SoraSwap.CodeReferralRead")

    def test_mirror_returns_local_and_parent_counters_or_zeroes(self):
        check_bundle(_model() + """
#guard ask file exampleFrame .main == some [1]
#guard ask file exampleFrame .config == some [10,1,300,6500,3500]
#guard ask file exampleFrame (.mirror 0) == some [1,300,6500,3500,100,1000,900,2,1,400,800,400,1]
#guard ask file exampleFrame (.mirror 1) == some [1,300,6500,3500,400,800,400,1,0,0,0,0,0]
#guard ask file exampleFrame (.mirror 2) == some [0,300,6500,3500,0,0,0,0,0,0,0,0,0]
#guard ask file {exampleFrame with actor := 3,book := book 1 0} (.mirror 0) ==
  ask file exampleFrame (.mirror 0)
""", ROOT / "formal")

    def test_views_only_perform_lookups_and_return_values(self):
        check_bundle(_model() + """
#guard ([0,1,2] : List (Fin 3)).all fun i => [.main,.config,CodeReferralBlocks.Action.mirror].all fun method =>
  let f := {exampleFrame with method,member := i}
  match inspect file f with
  | none => false
  | some r => (writes r.log).isEmpty && (packets r.log).isEmpty && (parse r).isNone &&
      r.log.all lookup && r.log.length == (match method with
        | .main => 0
        | .config => 5
        | _ => if i = 0 then 13 else 9)
""", ROOT / "formal")

    def test_adaptive_plans_can_observe_the_projection_and_nothing_else(self):
        check_bundle(MODEL + """
example {x : CodePolicy.Loaded} (ok : CodeReferralImage.Checked x)
    (child parent actor : Fin 4) (digits : Option Nat) (plan : Plan 3) :
    collect x.file exampleFrame plan =
      collect x.file (base digits cfg (book child parent) actor 2 .main) plan := by
  refine owners ok ?_ ?_ ?_ ?_ plan
  · rfl
  all_goals
    intro i
    simp only [exampleFrame,base,book]
    split
    · rfl
    · split <;> rfl
example {x : CodePolicy.Loaded} (ok : CodeReferralImage.Checked x) :
    ¬ (∀ plan, collect x.file exampleFrame plan =
      collect x.file {exampleFrame with config := {cfg with treasury := 2}} plan) := by
  intro all
  have seen := congrFun ((observations ok _ _).mp all) .config
  exact (by decide : config cfg ≠ config {cfg with treasury := 2}) seen
""", ROOT / "formal")


if __name__ == "__main__":
    unittest.main()
