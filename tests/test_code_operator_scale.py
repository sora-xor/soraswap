# SPDX-License-Identifier: Apache-2.0
"""Settlement ticks and precision of aggregate and per-service reserves."""
from pathlib import Path
import unittest

from lean_test_support import build_lean_modules
from test_code_operator_history import MODEL as HISTORY
from check_asset_access import check_bundle

ROOT = Path(__file__).resolve().parents[1]
MODEL = "import SoraSwap.CodeOperatorScale\n" + HISTORY + """
open CodeOperatorScale (Aligned enforce guarded)
set_option exponentiation.threshold 512
def sc (a : Ledger.Asset) := if a = 10 then 26 else 28
theorem units : LedgerScale.tick sc = tick := by
  funext a
  by_cases same : a = 10 <;> simp [LedgerScale.tick,tick,sc,same]

theorem precise : LedgerScale.Safe sc till := by
  refine ⟨backed,?_,?_,?_,?_⟩
  · intro a; unfold sc; split <;> decide
  · intro a
    rw [units]
    by_cases same : a = 10
    · subst a; decide +kernel
    · simp [till,same]
  · intro a i
    rw [units]
    by_cases same : a = 10
    · subst a
      have all : ∀ j : Fin 4, tick 10 ∣ till.balance 10 j := by decide +kernel
      exact all i
    · simp [till,same]
  · intro a
    rw [LedgerScale.limit,units]
    by_cases same : a = 10
    · subst a; decide +kernel
    · simp [till,same,tick]
theorem blank : Aligned sc start := by intro i x seen; cases seen
def checked (xs : List (Attempt 4 3)) := run tick start (xs.map (enforce sc))
"""


class OperatorScaleTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        build_lean_modules("SoraSwap.CodeOperatorScale")

    def test_ledger_guard_and_request_guard(self):
        check_bundle(MODEL + """
def amounts := [act 0 0 1 (.bond 101),act 0 0 1 (.bond 500),
  act 2 0 2 (.accrue 305),act 2 0 2 (.accrue 300),act 0 0 3 (.request 99),
  act 0 0 3 (.request 100),act 0 0 3 .claim,withdraw 7203]
def gross := run tick start (services ++ amounts)
def exactRun := checked (services ++ amounts)
#guard gross.2.drop 3 == [true,true,true,true,false,true,true,true]
#guard exactRun.2.drop 3 == [false,true,false,true,false,true,true,true]
#guard currency exactRun.1 == [1400,500,500,0]
#guard row exactRun.1 0 == some (400,0,0,0,false)
example : LedgerScale.Safe sc exactRun.1.ledger := by
  rw [show exactRun = checked (services ++ amounts) from rfl]
  unfold checked
  rw [← units]
  exact (CodeOperatorScale.checkedRun precise blank _).1
""", ROOT / "formal")

    def test_mixed_shared_debt_preserves_scale_and_backing(self):
        check_bundle(MODEL + """
def deposit (q : Nat) := act 1 2 140 (.accrue q)
def allAttempts := requests ++ [deposit 99,deposit 200,deposit 100]
def projected := guarded sc start allAttempts
def finalState := (run (LedgerScale.tick sc) start projected).1
#guard currency finalState == [1400,700,200,100]
#guard owed finalState 10 1 == 700 && owed finalState 10 3 == 100
example : LedgerScale.AtScale 26 (owed finalState 10 1) ∧
    LedgerScale.AtScale 26 (free finalState 10 1) := by
  obtain ⟨solvent,_,_,last,rows,_⟩ := CodeOperatorScale.started precise allAttempts
  exact CodeOperatorScale.reserves last rows solvent 10 1
example (i : Fin 3) (x : Service 4) (seen : finalState.book i = some x) :
    LedgerScale.AtScale (sc x.terms.bond) x.funds.bonded ∧
    LedgerScale.AtScale (sc x.terms.bond) x.funds.pending ∧
    LedgerScale.AtScale (sc x.terms.bond) x.funds.bondCash ∧
    LedgerScale.AtScale (sc x.terms.fee) x.funds.fees ∧
    LedgerScale.AtScale (sc x.terms.fee) x.funds.feeCash := by
  obtain ⟨solvent,sound,_,last,rows,_⟩ := CodeOperatorScale.started precise allAttempts
  exact CodeOperatorScale.quantities last sound rows solvent i x seen
""", ROOT / "formal")

    def test_arbitrary_checked_attempts(self):
        check_bundle(MODEL + """
example (xs : List (Attempt 4 3)) :
    let acts := guarded sc start xs
    let t := (run tick start acts).1
    Solvent t ∧ Sound tick t ∧ t.ledger.supply = till.supply ∧ LedgerScale.Safe sc t.ledger ∧
      Aligned sc t ∧ CodeOperatorScale.Fits sc (packets (journal tick start acts)) := by
  rw [← units]
  exact CodeOperatorScale.started precise xs
""", ROOT / "formal")


if __name__ == "__main__":
    unittest.main()
