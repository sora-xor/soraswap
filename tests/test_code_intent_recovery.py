# SPDX-License-Identifier: Apache-2.0
"""Race cancellation against settlement while registry answers change."""
from pathlib import Path
import unittest

from lean_test_support import build_lean_modules
from test_code_intent_commit import MODEL, _image
from test_code_intent_partial import SPARSE
from check_asset_access import check_bundle

ROOT = Path(__file__).resolve().parents[1]
IMPORTS = "import SoraSwap.CodeIntentRecovery\n"


class IntentRecoveryTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        build_lean_modules("SoraSwap.CodeIntentRecovery")

    def test_recover_every_unit_without_live_scales(self):
        check_bundle(IMPORTS + _image() + SPARSE + """
def expired := actor 0 99
def after := commit image missing cfg expired held 4 .cancel
def refund (ctx : Context 4) := execute image missing cfg ctx held 4 .cancel
#guard (refund expired).isSome && (refund maker).isSome
#guard (refund solver).isNone
#guard (refund {expired with assetOps := false}).isNone
#guard (refund {expired with auth := fun _ _ => false}).isNone
#guard after.ledger.balance 10 0 == 800 && after.ledger.balance 10 1 == 0
#guard after.ledger.balance 10 3 == 0
#guard after.ledger.balance 11 2 == 90
#guard (execute image both cfg solver after 4 (.fill 12)).isNone
#guard (execute image both cfg maker after 4 offer).isNone
#guard (execute image both cfg expired after 4 .cancel).isNone
""", ROOT / "formal")

    def test_first_admitted_exit_wins(self):
        check_bundle(IMPORTS + _image() + SPARSE + """
def settle (m : Registry) := commit image m cfg solver held 4 (.fill 12)
#guard observe (settle justInput) == observe held
#guard observe (settle justOutput) == observe held
#guard (execute image missing cfg maker (settle justInput) 4 .cancel).isSome
#guard (execute image missing cfg maker (settle both) 4 .cancel).isNone
#guard (execute image both cfg solver (settle both) 4 (.fill 12)).isNone
#guard (settle both).ledger.balance 10 2 == 180
#guard (settle both).ledger.balance 10 3 == 80
#guard (settle both).ledger.balance 11 0 == 12
""", ROOT / "formal")

    def test_changing_registry_history(self):
        check_bundle(IMPORTS + MODEL + SPARSE + """
open CodeIntentRecovery (Sequence)
variable {x : CodePolicy.Loaded} (ok : CodeIntentImage.Checked x)
def opened (x : CodePolicy.Loaded) := commit x.file justInput cfg maker start 4 offer
def blocked (x : CodePolicy.Loaded) :=
  commit x.file justOutput cfg solver (opened x) 4 (.fill 12)
theorem reached : Sequence x cfg start (blocked x) :=
  .next (.next .start justInput (compatible _) maker 4 offer)
    justOutput (compatible _) solver 4 (.fill 12)
include ok in
example {o : Escrow.Offer 4} {k : Nat}
    (found : (blocked x).book 4 = some ⟨o,k,none⟩) (who : o.owner = maker.actor) :
    let last := commit x.file missing cfg maker (blocked x) 4 .cancel
    last.ledger.balance o.asset o.owner =
      (blocked x).ledger.balance o.asset o.owner + o.amount :=
  (CodeIntentRecovery.repayment (m := missing) (ctx := maker) ok backed reached
    found rfl who rfl).2.1
include ok in
example {result : Result 4} (paid : execute x.file both cfg solver (blocked x) 4 (.fill 12) = some result)
    {t : Escrow.State 4} (later : Sequence x cfg result.state t) :
    execute x.file missing cfg maker t 4 .cancel = none :=
  CodeIntentRecovery.terminal ok (CodeIntentRecovery.history ok localBook reached).1
    (compatible _) (by trivial) paid later (compatible _) maker .cancel
""", ROOT / "formal")


if __name__ == "__main__":
    unittest.main()
