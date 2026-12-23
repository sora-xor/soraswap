# SPDX-License-Identifier: Apache-2.0
"""Refund and cancellation after a failed acceptance or a competing exit."""
from pathlib import Path
import unittest

from lean_test_support import build_lean_modules
from test_code_escrow_commit import _image
from check_asset_access import check_bundle

ROOT = Path(__file__).resolve().parents[1]
MODEL = """
open CodeEscrowRecovery (Reached exits custody_taker)
def selfOffer : Call 4 := .openEscrow 1 10 13 15 42
def locked := commit image cfg maker start 4 selfOffer
def due : Ledger.Op 4 := ⟨10,.transfer 1 0 13⟩
def exactGrant (i : Fin 4) (slot : Nat) : Context 4 :=
  {actor i slot with auth := fun _ op => op == due}
def recoverable (s : Escrow.State 4) :=
  s.ledger.balance 10 0 == 50 && s.ledger.balance 10 1 == 0 && s.ledger.supply 10 == 50
"""


class EscrowRecoveryTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        build_lean_modules("SoraSwap.CodeEscrowRecovery")
        cls.subject = "import SoraSwap.CodeEscrowRecovery\n" + _image() + MODEL

    def test_custody_as_taker_leaves_maker_withdrawable(self):
        check_bundle(self.subject + """
#guard locked.ledger.balance 10 1 == 13 && locked.ledger.balance 10 0 == 37
#guard refused (actor 1) locked 4 (.accept 42)
#guard refused (delivered 4 42) locked 4 .trigger
#guard refused (exactGrant 3 15) locked 4 .refund
#guard refused (exactGrant 3 16) locked 4 .cancel
#guard refused {(exactGrant 0 16) with assetOps := false} locked 4 .cancel
#guard refused {maker with auth := fun _ _ => false} locked 4 .cancel
#guard recoverable (commit image cfg (exactGrant 0 12) locked 4 .cancel)
#guard recoverable (commit image cfg (exactGrant 3 16) locked 4 .refund)
def forever := commit image cfg maker start 4 (.openEscrow 1 10 13 0 42)
#guard refused (exactGrant 3 991) forever 4 .refund
#guard recoverable (commit image cfg (exactGrant 0 991) forever 4 .cancel)
""", ROOT / "formal")

    def test_race_and_exact_history(self):
        check_bundle(self.subject + """
open CodeEscrowHistory (Attempt)
def fund : Attempt 4 := ⟨maker,4,selfOffer⟩
def leave : Attempt 4 := ⟨exactGrant 0 16,4,.cancel⟩
def expired : Attempt 4 := ⟨exactGrant 3 16,4,.refund⟩
def race (a b : Attempt 4) :=
  CodeEscrowBatch.run image cfg start [fund,⟨delivered 4 42,4,.trigger⟩,a,b,fund]
def winner (a b : Attempt 4) := (race a b).1
#guard (race leave expired).2 == [true,false,true,false,false]
#guard (race expired leave).2 == [true,false,true,false,false]
#guard recoverable (winner leave expired) && recoverable (winner expired leave)
#guard CodeEscrowRead.query image cfg maker (winner leave expired) 4 == some [1,13,15,42,3,16]
#guard CodeEscrowRead.query image cfg maker (winner expired leave) 4 == some [1,13,15,42,4,16]
example {x : CodePolicy.Loaded} (ok : CodeEscrowImage.Checked x) (backed : Ledger.Backed till)
    (xs : List (Attempt 4)) (o : Escrow.Offer 4) (h : Nat)
    (found : (CodeEscrowBatch.run x.file cfg start xs).1.book 4 = some ⟨o,h,none⟩)
    (self : o.kind = .escrow cfg.custody 42) (owner : o.owner = maker.actor) :
    ∃ out, execute x.file cfg maker (CodeEscrowBatch.run x.file cfg start xs).1 4 .cancel = some out :=
  (custody_taker (CodeEscrowRecovery.reached ok backed) found self
    (maker := maker) rfl owner rfl).1
""", ROOT / "formal")


if __name__ == "__main__":
    unittest.main()
