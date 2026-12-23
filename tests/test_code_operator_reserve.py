# SPDX-License-Identifier: Apache-2.0
"""Interleaved operator calls, third-party allocations and atomic native batches."""
from pathlib import Path
import unittest

from lean_test_support import build_lean_modules
from test_code_operator_commit import ASSETS
from test_code_operator_history import MODEL as HISTORY
from test_code_operator_image import ARTIFACT, _operator, _retained, _table, _words
from check_asset_access import check_bundle

ROOT = Path(__file__).resolve().parents[1]
MODEL = "import SoraSwap.CodeOperatorReserve\n" + HISTORY + ASSETS + """
open CodeOperatorReserve (Reserve Action Effect settled affordable spend income)
open CodeOperatorDefinitions (effective)
set_option maxHeartbeats 20000000

def outside : Reserve 4 := fun a i =>
  if a ≠ 10 then 0 else if i = 1 then 40 else if i = 0 then 500 else 0
def heldByOthers (s : State 4 3) := CodeOperatorReserve.reserved outside s
def unencumbered (s : State 4 3) := CodeOperatorReserve.free outside s
def allow : Ledger.Admit 4 := fun _ _ => true
def pay (fromId toId : Fin 4) (amount : Nat) : Ledger.Op 4 := ⟨10,.transfer fromId toId amount⟩
def external (ops : List (Ledger.Op 4)) : Action 4 3 := .other allow ops
def spendVault (amount : Nat) : Action 4 3 := .operator (act 1 2 50 (.accrue amount))
def prepared := (run tick start firstSet).1
def net := [pay 1 3 100,pay 3 1 40]
def newAsset : List (Ledger.Op 4) := [⟨22,.registerOnce⟩,⟨22,.mint 1 300⟩,⟨22,.burn 1 100⟩]
def actions : List (Action 4 3) :=
  [spendVault 61,external net,external [pay 1 3 1],.operator claim,.operator firstReq,
   .operator (withdraw 7220),external [pay 0 1 100],spendVault 100,
   external [⟨10,.burn 3 61⟩],external [⟨10,.burn 3 60⟩],
   external [pay 0 2 100,pay 0 2 2000],.other (fun _ _ => false) [pay 0 2 1],external newAsset]
def flags := [false,true,false,true,true,true,true,true,false,true,false,false,true]
def mixed (file : CodeImage.File) (protectedMode : Bool) :=
  CodeOperatorReserve.run file assets outside protectedMode prepared
"""

CHECKS = """
#guard currency prepared == [800,1400,200,0]
#guard heldByOthers prepared 10 1 == 1340 && unencumbered prepared 10 1 == 60
#guard affordable outside prepared (.operator (.deposit 10 1 3 60))
#guard !affordable outside prepared (.operator (.deposit 10 1 3 61))
#guard affordable outside prepared (.operator (.release 10 1 0 200))
#guard affordable outside prepared (.other net) &&
  !affordable outside prepared (.other [pay 1 3 100,pay 3 1 39])
#guard let y := mixed file true actions
  let effects := settled y.2
  y.2.map Option.isSome == flags && effects.length == 8 && currency y.1 == [1000,1040,200,100] &&
    y.1.ledger.supply 10 == 2340 && y.1.ledger.supply 22 == 200 && y.1.ledger.balance 22 1 == 200 &&
    owed y.1 10 1 == 1000 && owed y.1 10 3 == 100 &&
    unencumbered y.1 10 1 == 0 && unencumbered y.1 10 3 == 0 &&
    (effects.map (income 10 0)).sum == 300 && (effects.map (spend 10 0)).sum == 100 &&
    unencumbered y.1 10 0 == 500
#guard let failed := [external [pay 0 2 100,pay 0 2 2000],.operator (deny claim),
    .other (fun _ _ => false) [pay 1 3 1],external net.reverse]
  [false,true].all fun protect =>
    let out := mixed file protect failed
    (settled out.2).isEmpty && out.2.length == 4 && currency out.1 == currency prepared &&
      row out.1 0 == row prepared 0
#guard let interim := mixed file false [spendVault 61]
  interim.2.map Option.isSome == [true] &&
    interim.1.ledger.balance 10 1 == 1339 && heldByOthers interim.1 10 1 == 1340
#guard let restored := mixed file false [spendVault 61,external [pay 0 1 1]]
  restored.2.map Option.isSome == [true,true] &&
    restored.1.ledger.balance 10 1 == heldByOthers restored.1 10 1
"""


class OperatorReserveTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        build_lean_modules("SoraSwap.CodeOperatorReserve")

    def test_shared_reserves_and_external_netting(self):
        check_bundle(MODEL + f"def file : CodeImage.File := {_operator(_table(), _words())}\n" + CHECKS,
                     ROOT / "formal")

    @unittest.skipUnless(ARTIFACT.is_file(), "no retained OperatorRegistry image")
    def test_retained_shared_reserves_and_external_netting(self):
        check_bundle(MODEL + f"def file : CodeImage.File := {_retained()}\n" + CHECKS, ROOT / "formal")

    def test_arbitrary_checked_and_unrestricted_mixed_traces(self):
        check_bundle(MODEL + """
theorem backedStart : Sound (effective assets) start :=
  (OperatorExecution.initialized (effective assets) 3 backed).1
theorem protectedStart : CodeOperatorReserve.Solvent outside start := by
  intro coin i
  have nil : owed start coin i = 0 := by rfl
  rw [CodeOperatorReserve.reserved,nil,Nat.zero_add]
  by_cases same : coin = 10
  · subst coin
    exact (by decide +kernel : ∀ j, outside 10 j ≤ start.ledger.balance 10 j) i
  · simp [outside,same]
example {x} (ok : CodeOperatorImage.Checked x) (xs : List (Action 4 3)) :
    let out := CodeOperatorReserve.run x.file assets outside true start xs
    CodeOperatorReserve.Solvent outside out.1 ∧ Ledger.Backed out.1.ledger ∧
      out.2.length = xs.length := by
  have protectedTrace := CodeOperatorReserve.protectedRun ok backedStart protectedStart xs
  exact ⟨protectedTrace.1,protectedTrace.2.1.backed,
    (CodeOperatorReserve.mixed ok backedStart outside true xs).2.1⟩
example {x} (ok : CodeOperatorImage.Checked x) (xs : List (Action 4 3)) :
    (∀ l r, xs = l ++ r → CodeOperatorReserve.Solvent outside
      (CodeOperatorReserve.run x.file assets outside false start l).1) ↔
      CodeOperatorReserve.Funded x.file assets outside start xs :=
  CodeOperatorReserve.each ok backedStart protectedStart xs
""", ROOT / "formal")


if __name__ == "__main__":
    unittest.main()
