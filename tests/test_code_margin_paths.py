# SPDX-License-Identifier: Apache-2.0
"""Concrete host witnesses for the margin interpreter."""
from pathlib import Path
import unittest

from lean_test_support import build_lean_modules
from test_code_margin_image import ARTIFACT, _margin, _retained, _table, _words
from check_asset_access import check_bundle

ROOT = Path(__file__).resolve().parents[1]
MODEL = """
import SoraSwap.CodeMarginPaths
open SoraSwap CodeMarginPaths
open CodeMarginMachine (Path)
open CodeMarginSelect (select Frame)
open CodeMarginRuntime (inspect preview)
open CodeMarginSpec (spec paths)
set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 20000000
"""
CHECKS = """
#guard paths.all fun p =>
  select (sample p) == p && metadata (sample p) && inspect file (sample p) == some (spec p)
#guard (paths.filter fun p => (preview file (sample p)).isSome).length == 31
#guard (concrete.filter fun p => (preview file (sample p)).isSome).length == 27
#guard paths.all fun p =>
  let accepted := (preview file (sample p)).isSome
  match (spec p).final with
  | .aborted .. => !accepted
  | .returned .. => accepted == decide (p.action ∉ [CodeMarginBlocks.Action.main,.market,.health,.approval,.penalty])
"""


class MarginPathsTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        build_lean_modules("SoraSwap.CodeMarginPaths")

    def test_all_frames_and_consistency_exclusions(self):
        check_bundle(MODEL + """
example : paths.filter (fun p => !concrete.contains p) =
    [.deposit (.self false),.withdraw (.checked .zero false),
     .liquidate (.settled false false false false),.liquidate (.settled false false false true),
     .liquidate (.settled false true false false),.liquidate (.settled false true false true)] := by
  decide +kernel
example (p : Path) : ∃ f : Frame 4, metadata f = true ∧ select f = p :=
  ⟨sample p,(witness p).2.1,(witness p).1⟩
example {n : Nat} (f : Frame n) (ok : sane f = true) :
    select f ∈ concrete := by
  exact List.mem_filter.mpr ⟨CodeMarginSpec.exhaustive _,(possible _).mp ⟨n,f,ok,rfl⟩⟩
example : ¬ (∃ n, ∃ f : Frame n, metadata f = true ∧ MarginExecution.Projection.valid f.market ∧
    select f = .withdraw (.checked .zero false)) := by rw [market]; simp
#guard (paths.filter (fun p => validMarket (sample p))).length == 81
#guard (paths.filter (fun p => sane (sample p))).length == 76
""", ROOT / "formal")

    def test_canonical_definition_and_rounding(self):
        check_bundle(MODEL + """
def rounded := sample (.liquidate (.settled true true false true))
def implicit := {rounded with explicit := false,market := {rounded.market with tick := 1}}
#guard sane rounded && sane implicit
#guard select rounded == .liquidate (.settled true true false true)
#guard select implicit == .liquidate (.settled false true true true)
#guard !metadata {rounded with explicit := false}
#guard !metadata {rounded with configured := false}
#guard !metadata {rounded with market := {rounded.market with tick := 7}}
#guard !metadata {rounded with stored := false}
#guard select (sample (.lock (.denied false))) == .lock (.denied false)
#guard select {sample (.lock (.denied false)) with stored := true} == .lock (.denied true)
""", ROOT / "formal")

    def test_inspect_every_concrete_frame(self):
        check_bundle(MODEL + f"def file : CodeImage.File := {_margin(_table(), _words())}\n" + CHECKS,
                     ROOT / "formal")

    @unittest.skipUnless(ARTIFACT.is_file(), "no retained PortfolioMargin image")
    def test_retained_concrete_frames(self):
        check_bundle(MODEL + f"def file : CodeImage.File := {_retained()}\n" + CHECKS, ROOT / "formal")


if __name__ == "__main__":
    unittest.main()
