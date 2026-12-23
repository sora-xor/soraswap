# SPDX-License-Identifier: Apache-2.0
"""Two referral books share one reward treasury and its available surplus."""
from pathlib import Path
import unittest

from lean_test_support import build_lean_modules
from test_code_referral_batch import MODEL as BATCH, _model as batch_model
from check_asset_access import check_bundle

ROOT = Path(__file__).resolve().parents[1]
IMPORT = "import SoraSwap.CodeReferralReserve\n"
SHARED = """
open CodeReferralReserve (Family World Action empty total step Solvent Coherent)

def family : Family 4 2 :=
  ⟨10,1,digits,fun i => {cfg with threshold := if i = 0 then 300 else 600}⟩
theorem coherent : Coherent family := by
  refine ⟨?_,fun _ => rfl,fun _ => rfl,fun _ => rfl⟩
  intro i
  exact ⟨show 0 < (if i = 0 then 300 else 600 : Nat) by split <;> decide,config.2⟩

abbrev Request := Action 4 3 2
def opening := empty till 3 2
def grants : Ledger.Admit 4 := fun _ _ => true
def deposits : List Request :=
  [.call 0 (bind 3 0 none),.call 1 (bind 2 0 none),.call 0 (fund 500),.call 1 (fund 600)]
def firstClaim : Request := .call 0 claim
def secondClaim : Request := .call 1 (pay 2 0 .claim)
def debit (amount : Nat) : Request := .other grants [⟨10,.transfer 1 0 amount⟩]
"""


def _model():
    return IMPORT + batch_model() + SHARED + """
def fundedWorld := (CodeReferralReserve.run file family opening deposits).1
def settle (xs : List Request) := CodeReferralReserve.run file family fundedWorld xs
"""


class ReferralReserveTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        build_lean_modules("SoraSwap.CodeReferralReserve")

    def test_each_book_owes_the_owner_of_its_own_name(self):
        check_bundle(_model() + """
#guard (CodeReferralReserve.run file family opening deposits).2 == [true,true,true,true]
#guard fundedWorld.books 0 0 == ⟨some 3,none,500,500,0,0⟩
#guard fundedWorld.books 1 0 == ⟨some 2,none,600,600,0,0⟩
#guard total fundedWorld == 1100 && fundedWorld.ledger.balance 10 1 == 1200
#guard (settle [.call 1 claim,.call 0 (pay 2 0 .claim)]).2 == [false,false]
#guard (step file family fundedWorld secondClaim).any fun w =>
  total w == 500 && w.ledger.balance 10 1 == 600 &&
  w.books 0 0 == fundedWorld.books 0 0 && w.books 1 0 == ⟨some 2,none,0,600,600,1⟩
def cleared := settle [secondClaim,secondClaim,firstClaim,firstClaim]
#guard cleared.2 == [true,false,true,false]
#guard total cleared.1 == 0 && cleared.1.ledger.balance 10 1 == 100
#guard cleared.1.ledger.balance 10 3 == 500 && cleared.1.ledger.balance 10 2 == 600
""", ROOT / "formal")

    def test_threshold_and_parent_credits_remain_local_to_each_registry(self):
        check_bundle(_model() + """
def joined : List Request := [.call 0 parent,.call 0 child,.call 1 (bind 2 0 none),
  .call 0 (fund 500),.call 1 (fund 500),firstClaim,secondClaim]
def mixed := CodeReferralReserve.run file family opening joined
#guard mixed.2 == [true,true,true,true,true,true,false]
#guard mixed.1.books 0 0 == ⟨some 3,some 1,0,300,300,1⟩
#guard mixed.1.books 0 1 == ⟨some 2,none,200,200,0,0⟩
#guard mixed.1.books 1 0 == ⟨some 2,none,500,500,0,0⟩
#guard total mixed.1 == 700 && mixed.1.ledger.balance 10 1 == 800
def topped := CodeReferralReserve.run file family mixed.1 [.call 1 (fund 100),secondClaim]
#guard topped.2 == [true,true]
#guard total topped.1 == 200 && topped.1.ledger.balance 10 1 == 300
#guard topped.1.books 0 1 == mixed.1.books 0 1
""", ROOT / "formal")

    def test_external_debit_must_cover_the_sum_even_if_each_book_fits_alone(self):
        check_bundle(_model() + """
#guard (CodeReferralReserve.execute file family fundedWorld (debit 200)).any fun w =>
  w.ledger.balance 10 1 == 1000 && total w == 1100 &&
  ReferralExecution.due (w.books 0) ≤ w.ledger.balance 10 1 &&
  ReferralExecution.due (w.books 1) ≤ w.ledger.balance 10 1
#guard (step file family fundedWorld (debit 200)).isNone
#guard (step file family fundedWorld (debit 100)).any fun w =>
  total w == 1100 && w.ledger.balance 10 1 == 1100
def guarded := settle [debit 200,firstClaim,debit 200,debit 100,secondClaim]
#guard guarded.2 == [false,true,false,true,true]
#guard total guarded.1 == 0 && guarded.1.ledger.balance 10 1 == 0
#guard guarded.1.ledger.balance 10 0 == 500 && guarded.1.ledger.supply 10 == 1600
#guard guarded.1.ledger.balance 10 3 == 500 && guarded.1.ledger.balance 10 2 == 600
""", ROOT / "formal")

    def test_complete_external_batch_and_ledger_admission(self):
        check_bundle(_model() + """
def exchange : List (Ledger.Op 4) := [⟨10,.transfer 1 0 200⟩,⟨10,.transfer 0 1 100⟩]
def protectedGrant := CodeReferralReserve.protect family fundedWorld grants
#guard (step file family fundedWorld (.other grants exchange)).isSome
#guard (step file family fundedWorld (.other protectedGrant exchange)).isNone
#guard (step file family fundedWorld (.other protectedGrant exchange.reverse)).any fun w =>
  w.ledger.balance 10 0 == 500 && w.ledger.balance 10 1 == 1100 && total w == 1100
def blockedSecond : Ledger.Admit 4 := fun l _ => l.balance 10 1 == 1200
def result := settle [.other blockedSecond exchange,.other grants exchange,secondClaim,firstClaim]
#guard result.2 == [false,true,true,true]
#guard total result.1 == 0 && result.1.ledger.balance 10 1 == 0
#guard result.1.ledger.balance 10 0 == 500 && result.1.ledger.supply 10 == 1600
#guard result.1.ledger.balance 10 3 == 500 && result.1.ledger.balance 10 2 == 600
""", ROOT / "formal")

    def test_arbitrary_interleavings_preserve_total_backing(self):
        check_bundle(IMPORT + BATCH + SHARED + """
example {x : CodePolicy.Loaded} (ok : CodeReferralImage.Checked x) (xs : List Request) :
    let result := CodeReferralReserve.run x.file family opening xs
    total result.1 ≤ result.1.ledger.balance 10 1 :=
  CodeReferralReserve.started ok coherent backed xs

open CodeReferralReserve (Safe free credits debits)
example {x : CodePolicy.Loaded} {w v : World 4 3 2} {ops : List (Ledger.Op 4)}
    (prior : Safe family w)
    (ran : CodeReferralReserve.execute x.file family w (.other grants ops) = some v) :
    step x.file family w (.other grants ops) = some v ↔
      debits family ops ≤ free family w + credits family ops := by
  rw [CodeReferralReserve.guarded (x := x) prior ran]
  split <;> simp_all

example {x : CodePolicy.Loaded} {w v : World 4 3 2} {a : Attempt 4 3}
    (ok : CodeReferralImage.Checked x) (prior : Safe family w)
    (ran : CodeReferralReserve.execute x.file family w (.call 0 a) = some v) :
    free family v = free family w ∧ v.books 1 = w.books 1 := by
  obtain ⟨_,same,_,other⟩ := CodeReferralReserve.maintained ok coherent prior ran
  exact ⟨same,other 1 (by decide)⟩
""", ROOT / "formal")


if __name__ == "__main__":
    unittest.main()
