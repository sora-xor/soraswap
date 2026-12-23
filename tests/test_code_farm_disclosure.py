# SPDX-License-Identifier: Apache-2.0
"""Keep host comparison inputs distinct from public reads and ledger admission."""
from pathlib import Path
import unittest

from lean_test_support import build_lean_modules
from test_code_farm_commit import program
from check_asset_access import check_bundle

ROOT = Path(__file__).resolve().parents[1]


class FarmDisclosureTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        build_lean_modules("SoraSwap.CodeFarmDisclosure", "SoraSwap.FarmProgramExamples")
        cls.source = "import SoraSwap.CodeFarmDisclosure\n" + program() + """
open CodeFarmDisclosure
open CodeFarmQuestions (paths)
"""

    def test_all_publications(self):
        check_bundle(self.source + """
#guard paths.all fun p =>
  (CodeFarmMachine.interpret file p).map published == some (CodeFarmDisclosure.expected p)
#guard observe file {method := .root .mirror,owner := some false} == some []
#guard observe file {method := .root .debt,owner := none} == some [.lit 21]
""", ROOT / "formal")

    def test_comparison_and_view_replies(self):
        check_bundle(self.source + """
def changed := {ready with positions := CodeFarmRead.owners (fun _ _ => 2) ready.positions}
#guard [CodeFarmViews.Query.mirror "alpha",.debt "alpha",.state,.main,.config].all fun q =>
  CodeFarmViews.read file venue ready host.stored q == CodeFarmViews.read file venue changed host.stored q
#guard comparison file ready "alpha" 1 == some [.account 1,.account 1]
#guard comparison file ready "missing" 1 == some [.errorTable]
#guard comparison file ready "alpha" 3 == some [.account 1,.account 3,.errorTable]
#guard comparison file changed "alpha" 3 == some [.account 2,.account 3,.errorTable]
""", ROOT / "formal")

    def test_pre_admission_host_arguments(self):
        check_bundle(self.source + """
def pay (kind : FarmJournal.Method) (who : Fin 4) (q : Nat) : FarmJournal.Payment 4 :=
  ⟨kind,who,q,fun _ _ => false⟩
def splitAssets := {venue with reward := 44}
#guard candidate file splitAssets (pay .stake 1 3) ==
  some [.account 1,.account 0,.account 1,.account 0,.asset 10,.quantity 3,.scope 0]
#guard candidate file splitAssets (pay .claim 2 5) ==
  some [.account 0,.account 2,.account 0,.account 2,.asset 44,.quantity 5,.scope 0]
#guard candidate file splitAssets (pay .fund 0 1) == some [.account 0,.account 0,.errorTable]
#guard candidate file splitAssets (pay .unstake 2 0) == some []
#guard (CodeFarmPayment.move file splitAssets (pay .stake 1 3)).isSome
#guard (Ledger.step (pay .stake 1 3).auth ready.ledger
  (FarmJournal.operation splitAssets (pay .stake 1 3))).isNone
""", ROOT / "formal")


if __name__ == "__main__":
    unittest.main()
