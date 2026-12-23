# SPDX-License-Identifier: Apache-2.0
"""Concrete host witnesses for the operator interpreter."""
from pathlib import Path
import unittest

from lean_test_support import build_lean_modules
from test_code_operator_image import ARTIFACT, _operator, _retained, _table, _words
from check_asset_access import check_bundle

ROOT = Path(__file__).resolve().parents[1]
MODEL = """
import SoraSwap.CodeOperatorPaths
open SoraSwap CodeOperatorPaths
open CodeOperatorMachine (Path)
open CodeOperatorSelect (select Frame)
open CodeOperatorRuntime (inspect preview)
open CodeOperatorSpec (spec paths)
set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 20000000
"""
CHECKS = """
#guard concrete.all fun p =>
  select (sample p) == p && sane (sample p) && inspect file (sample p) == some (spec p)
#guard (concrete.filter fun p => (preview file (sample p)).isSome).length == 26
#guard concrete.all fun p =>
  let accepted := (preview file (sample p)).isSome
  match (spec p).final with
  | .aborted .. => !accepted
  | .returned .. => accepted == decide (p.action ∉ [CodeOperatorBlocks.Action.main,.state,.unbond])
"""


class OperatorPathsTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        build_lean_modules("SoraSwap.CodeOperatorPaths")

    def test_only_implicit_precision_failure_has_no_frame(self):
        check_bundle(MODEL + """
example : paths.filter (fun p => !concrete.contains p) = [.request (.bad false)] := by decide +kernel
example (p : Path) (h : p ∈ concrete) : ∃ f : Frame 4, select f = p := by
  exact ⟨sample p,(witness (by simpa using (List.mem_filter.mp h).2)).1⟩
example {n : Nat} (f : Frame n) : select f ≠ .request (.bad false) := implicitExact f
#guard select (sample (.request (.bad true))) == .request (.bad true)
#guard select (sample (.request (.bad false))) == .request (.saved false false false false)
#guard select {sample (.request (.bad true)) with digits := some 28} ==
  .request (.saved true false false false)
""", ROOT / "formal")

    def test_inspect_every_concrete_frame(self):
        check_bundle(MODEL + f"def file : CodeImage.File := {_operator(_table(), _words())}\n" + CHECKS,
                     ROOT / "formal")

    @unittest.skipUnless(ARTIFACT.is_file(), "no retained OperatorRegistry image")
    def test_retained_concrete_frames(self):
        check_bundle(MODEL + f"def file : CodeImage.File := {_retained()}\n" + CHECKS, ROOT / "formal")


if __name__ == "__main__":
    unittest.main()
