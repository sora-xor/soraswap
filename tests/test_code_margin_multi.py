# SPDX-License-Identifier: Apache-2.0
"""Global account keys, explicit versus stored markets and rejected commands."""
import unittest

from lean_test_support import build_lean_modules
from test_code_margin_commit import ROOT, program
from test_code_margin_image import ARTIFACT
from check_asset_access import check_bundle

COMMON = """
open CodeMarginRouting (Request Directory Registration Coherent Stable)
open CodeMarginRegistry (Command)
open CodeMarginBook (Book)
def blank : Book 4 3 2 :=
  ⟨till,fun _ => none,fun _ => none,fun _ => none,fun _ => false,fun _ => none⟩
def assets : Directory := ⟨fun _ => some 26,fun _ => true⟩
def listing : Registration 4 2 := ⟨0,2,10,1,10000*S,10000*S,true⟩
def second : Registration 4 2 := {listing with market := 1,actor := 3}
def route (i : Fin 2) (a : Attempt 4 3) : Request 4 3 2 :=
  ⟨i,a.actor,a.id,a.method,a.granted,a.auth⟩
def send (i : Fin 2) (a : Attempt 4 3) : Command 4 3 2 := .call (route i a)
def ordered : List (Command 4 3 2) :=
  [.register listing,.register second,.register {listing with actor := 0},
   send 0 (deposit 700),send 1 (deposit 100),send 1 (approve 1200),
   send 0 (approve 901),send 1 (act 3 0 (.lock 600)),send 0 (lock 900),
   send 1 (withdraw 100),send 1 (price 0),send 0 (price 0),
   send 1 (deny liquidate),send 1 liquidate,send 0 liquidate,
   send 1 (act 0 1 (.deposit 100)),send 1 (act 0 1 (.approve 0)),send 0 (act 0 1 (.withdraw 100))]
def routed := CodeMarginMulti.run file assets blank ordered
def finalBook := routed.1
"""

CHECKS = """
#guard routed.2 == [true,true,false,true,false,false,true,false,true,false,false,true,
  false,true,false,true,true,true]
#guard (finalBook.markets 0).map (·.controller) == some 2
#guard (finalBook.markets 1).map (·.controller) == some 3
#guard finalBook.linked 0 == some 0 && finalBook.linked 1 == some 1
#guard finalBook.stored 1 && finalBook.approved 1 && !(finalBook.approved 2)
#guard finalBook.rates 0 == some 0 && finalBook.rates 1 == none
#guard row (finalBook.localState 0) 0 == some (0,0,0,901,10000*S,1)
#guard row (finalBook.localState 1) 0 == none && row (finalBook.localState 0) 1 == none
#guard row (finalBook.localState 1) 1 == some (0,0,0,0,10000*S,0)
#guard currency (finalBook.localState 0) == [800,100,1500,0]
#guard (CodeMarginPortfolio.ops assets blank ordered).map transfer ==
  [(10,0,1,700),(10,1,2,700),(10,0,1,100),(10,1,0,100)]
example {x} (xs : List (Command 4 3 2)) (ok : CodeMarginImage.Checked x) :
    let u := (CodeMarginMulti.run x.file assets blank xs).1
    u.ledger.supply = till.supply ∧ Ledger.Backed u.ledger := by
  have eq := CodeMarginGlobal.verified (d := assets) (b := blank) (xs := xs) ok
  exact ⟨eq.2.1,eq.2.2.1 backed⟩
example {x} (xs : List (Command 4 3 2)) (ok : CodeMarginImage.Checked x) :
    Coherent (CodeMarginMulti.run x.file assets blank xs).1 := by
  have init : Coherent blank := by simp [Coherent,blank]
  have fixed : Stable assets blank := by simp [Stable,blank]
  exact (CodeMarginMulti.preserved ok init fixed xs).1
"""


def model(retained=False):
    return "import SoraSwap.CodeMarginGlobal\n" + program(retained) + COMMON


class MarginMultiTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        build_lean_modules("SoraSwap.CodeMarginGlobal", "SoraSwap.CodeMarginBatch")

    def test_global_links(self):
        check_bundle(model() + CHECKS, ROOT / "formal")

    @unittest.skipUnless(ARTIFACT.is_file(), "no retained PortfolioMargin image")
    def test_retained_global_links(self):
        check_bundle(model(True) + CHECKS, ROOT / "formal")

    def test_registration_bounds_and_rollback(self):
        check_bundle(model() + """
def attempts : List (Command 4 3 2) :=
  [.register {listing with admin := false},send 0 (deposit 100),
   .register {listing with risk := 0},.register {listing with threshold := -1},
   .register {listing with risk := 10000*S+1},.register {listing with threshold := 10000*S+1},
   .register listing,send 0 (act 1 1 (.deposit 100)),send 0 (deny (deposit 100)),
   send 1 (deposit 100),send 0 (deposit 100)]
def checked := CodeMarginMulti.run file assets blank attempts
#guard checked.2 == [false,false,false,false,false,false,true,false,false,false,true]
#guard checked.1.linked 1 == none && (checked.1.row 1).isNone
#guard checked.1.linked 0 == some 0 && checked.1.rate 0 == 500*S
#guard (checked.1.markets 0).map (·.tick) == some 100
#guard currency (checked.1.localState 0) == [1400,200,800,0]
""", ROOT / "formal")


if __name__ == "__main__":
    unittest.main()
