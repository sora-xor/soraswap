# SPDX-License-Identifier: Apache-2.0
"""A refused conversion or absent definition cannot silently substitute a payment."""
from pathlib import Path
import unittest

from lean_test_support import build_lean_modules
from test_code_farm_commit import program
from check_asset_access import check_bundle

ROOT = Path(__file__).resolve().parents[1]
MODEL = """
open CodeFarmRefusal (complete)
open CodeFarmClaim (Host)

def missing := {host with found := false}
def badSlot := {host with emissionOK := false}
def badPosition := {host with creditOK := false}
def harvest := request 4 1 (.claim "alpha")
def available := request 5 3 (.fundRewards 1)
def failed (g : Host) (r : FarmCalls.Request 4) :=
  (execute file g venue restored r).isNone &&
    state (commit file g venue restored r) == state restored &&
    paid (commit file g venue restored r) == paid restored
def sequence (g : Host) (rs : List (FarmCalls.Request 4)) := run file g venue restored rs
"""


class FarmRefusalTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        build_lean_modules("SoraSwap.CodeFarmRefusal", "SoraSwap.FarmProgramExamples")
        cls.source = "import SoraSwap.CodeFarmRefusal\n" + program() + MODEL

    def test_stop_and_recover(self):
        check_bundle(self.source + """
#guard (report file host venue restored harvest).isSome
#guard [missing,badPosition,badSlot].all fun g => failed g harvest
#guard (execute file badSlot venue restored available).isNone
#guard (report file badPosition venue restored available).isSome
#guard (report file missing venue restored available).isSome
#guard [missing,badPosition].all fun g =>
  let endState := sequence g [harvest,available]
  let control := sequence host [available]
  state endState == state control && paid endState == paid control
#guard (execute file missing venue restored (request 2 2 (.claim "alpha"))).bind error ==
  some .stakerMismatch
""", ROOT / "formal")

    def test_host_refusal_subsequence(self):
        check_bundle(self.source + """
example {x} (checked : CodeFarmImage.Checked x) (rs : List (FarmCalls.Request 4)) :
    ∃ completed, completed.Sublist rs ∧
      run x.file missing venue restored rs = FarmProgram.run venue restored completed :=
  CodeFarmRefusal.history checked (g := missing) ⟨rfl,rfl,rfl,by decide,by decide⟩ _ _
example {x} (checked : CodeFarmImage.Checked x)
    {out} (got : execute x.file badSlot venue restored available = some out) :
    FarmProgram.invoke venue restored available = out :=
  CodeFarmRefusal.returned checked (g := badSlot) ⟨rfl,rfl,rfl,by decide,by decide⟩ got
""", ROOT / "formal")


if __name__ == "__main__":
    unittest.main()
