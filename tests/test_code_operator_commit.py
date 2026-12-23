# SPDX-License-Identifier: Apache-2.0
"""Operator proposals, admission, payments, native return values and rollback."""
from pathlib import Path
import unittest

from lean_test_support import build_lean_modules
from test_code_operator_history import MODEL as HISTORY
from test_code_operator_image import ARTIFACT, _operator, _retained, _table, _words
from check_asset_access import check_bundle

ROOT = Path(__file__).resolve().parents[1]
ASSETS = """
open CodeOperatorSelect (Registry input)
open CodeOperatorCommit (commit proposal Complete)
open CodeOperatorRuntime (inspect preview)
def assets : Registry := fun a => some (if a = 10 then some 26 else none)
theorem complete : Complete assets tick := by
  intro a
  refine ⟨_,rfl,?_⟩
  by_cases same : a = 10 <;> simp [tick,CodeOperatorSelect.tick,same]
"""

MODEL = "import SoraSwap.CodeOperatorCommit\n" + HISTORY + ASSETS + """
set_option maxHeartbeats 20000000
def before := (run tick start firstSet).1
def pending := (run tick start firstPart).1
def wake := beat 32 (almost + 1)
def active := (run tick pending [wake]).1
def draft (file : CodeImage.File) (s : State 4 3) (a : Attempt 4 3) :=
  preview file (input assets a.ctx s a.call)
def after (file : CodeImage.File) (s : State 4 3) (a : Attempt 4 3) :=
  (commit file assets a.ctx s a.call).state
def snapshot (s : State 4 3) :=
  (([0,1,2] : List (Fin 3)).map (fun i => (row s i,due s i)),s.delay,currency s,s.ledger.supply 10)
def unchanged (file : CodeImage.File) (defs : Registry) (s : State 4 3) (a : Attempt 4 3) :=
  let out := commit file defs a.ctx s a.call
  (CodeOperatorCommit.execute file defs a.ctx s a.call).isNone &&
    out.receipt.event.isNone && (payments out.receipt.flow).isEmpty && snapshot out.state == snapshot s
"""

CHECKS = """
#guard (draft file start (register 0 0 1)).bind (·.health) == some (10000*10^28)
#guard row (after file start (register 0 0 1)) 0 == some (0,0,0,0,true)
#guard unchanged file assets start (register 0 0 1 0)
#guard unchanged file assets before (register 0 2 3)
#guard unchanged file assets before (delay 0) && unchanged file assets before (delay 1000001)
#guard (after file before (delay 1000000)).delay == some 1000000
#guard (draft file pending wake).bind (·.health) == some (5000*10^28)
#guard row (after file pending wake) 0 == some (300,400,200,32,false)
#guard unchanged file assets pending claim
#guard unchanged file assets pending (withdraw 129)
#guard (draft file active claim).bind (·.amount) == some 200
#guard (draft file active (withdraw 130)).bind (·.amount) == some 400
#guard (draft file active (deny claim)).isSome
#guard unchanged file assets active (deny claim) && unchanged file assets active (deny (withdraw 130))
#guard unchanged file assets active (deny (act 0 0 50 (.bond 100)))
#guard unchanged file assets active (act 0 0 50 (.bond 900))
#guard unchanged file assets active (deny (act 2 0 50 (.accrue 200)))
#guard (draft file before firstReq).isSome
#guard due (after file before firstReq) 0 == 7220
#guard unchanged file (fun _ => none) before firstReq
#guard unchanged file assets before (act 0 0 20 (.request 101))
#guard (CodeOperatorCommit.execute file (fun _ => some none) firstReq.ctx before
  (.act 0 (.request 101))).isSome
#guard unchanged file assets before (act 1 0 20 (.request 100))
#guard unchanged file assets before {firstReq with ctx := who 0 20 .entry}
#guard unchanged file assets active {claim with ctx := who 0 33 .admin}
def paid := after file active claim
def settled := after file paid (withdraw 130)
#guard row paid 0 == some (300,400,0,32,false) && currency paid == [1000,1200,200,0]
#guard row settled 0 == some (300,0,0,32,false) && currency settled == [1400,800,200,0]
#guard unchanged file assets settled claim && unchanged file assets settled (withdraw 131)
#guard due settled 0 == 130

-- A preloaded row with coincident owner and bond vault. The trap follows the clear.
def coincide (r : Service 4) : Service 4 := {r with terms := {r.terms with bondVault := r.terms.owner}}
def overlap := {active with book := fun i => (active.book i).map coincide}
def trap := input assets (withdraw 130).ctx overlap (withdraw 130).call
#guard match inspect file trap with
  | some r => r.final == .aborted 2 19 &&
      CodeOperatorDecode.writes r.log == [(CodeOperatorSpec.key 29,.encoded 10 (.lit 1))] &&
      (CodeOperatorDecode.packets r.log).isEmpty
  | _ => false
#guard (preview file trap).isNone && unchanged file assets overlap (withdraw 130)
#guard available .pending (after file overlap (withdraw 130)) 0 == 400
"""


class OperatorCommitTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        build_lean_modules("SoraSwap.CodeOperatorCommit", "SoraSwap.CodeOperatorHistory")

    def test_execution_and_staged_rollback(self):
        check_bundle(MODEL + f"def file : CodeImage.File := {_operator(_table(), _words())}\n" + CHECKS,
                     ROOT / "formal")

    @unittest.skipUnless(ARTIFACT.is_file(), "no retained OperatorRegistry image")
    def test_retained_execution_and_staged_rollback(self):
        check_bundle(MODEL + f"def file : CodeImage.File := {_retained()}\n" + CHECKS, ROOT / "formal")

    def test_verified_commit_and_missing_definition(self):
        check_bundle(MODEL + """
example {x : CodePolicy.Loaded} (ok : CodeOperatorImage.Checked x)
    (s : State 4 3) (a : Attempt 4 3) :
    CodeOperatorCommit.execute x.file assets a.ctx s a.call = execute tick a.ctx s a.call :=
  CodeOperatorCommit.posted ok (CodeOperatorCommit.compatible complete)
example {x : CodePolicy.Loaded} (ok : CodeOperatorImage.Checked x) :
    CodeOperatorCommit.execute x.file (fun _ => none) firstReq.ctx before firstReq.call = none := by
  have present : ∃ r, before.book 0 = some r := ⟨_,rfl⟩
  obtain ⟨r,seen⟩ := present
  simp only [CodeOperatorCommit.execute,firstReq,act]
  rw [CodeOperatorCommit.missing (assets := fun _ => none) seen (by rfl) ok]
  rfl
""", ROOT / "formal")


if __name__ == "__main__":
    unittest.main()
