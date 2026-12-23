# SPDX-License-Identifier: Apache-2.0
"""Router view returns, fixed lookup traces and adaptive public observations."""
from pathlib import Path
import unittest

from lean_test_support import build_lean_modules
from test_code_intent_image import _intent, _table, _words
from check_asset_access import check_bundle

ROOT = Path(__file__).resolve().parents[1]
MODEL = """
import SoraSwap.CodeIntentRead
open SoraSwap CodeIntentRead
open CodeIntentSelect (base Registry)
open CodeIntentExecution (inspect preview)
open CodeIntentDecode (writes packets)
set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 20000000

def cfg : Escrow.Config 4 := ⟨1,3,fun _ => 1,by simp⟩
def market : Registry := fun _ => some (some 28)
def viewer : EscrowExecution.Context 4 := ⟨0,19,false,none,none,fun _ _ => false⟩
def other : EscrowExecution.Context 4 := ⟨3,40,true,some 9,some 4,fun _ _ => true⟩
def till : Ledger.State 4 := ⟨fun _ => .unlimited,fun _ => 0,fun _ _ => 0⟩
def exampleState (maker solver : Fin 4) (asset output time : Nat) (l : Ledger.State 4) :
    Escrow.State 4 :=
  let terms : Escrow.Offer 4 := ⟨maker,asset,80,50,.intent output 23 2500 67⟩
  ⟨l,fun i => match i with
    | 0 => some ⟨terms,time,none⟩
    | 1 => some ⟨terms,time,some ⟨solver,time+1,.filled 25 20⟩⟩
    | 2 => some ⟨terms,time,some ⟨maker,time+1,.cancelled⟩⟩
    | _ => none⟩
def book := exampleState 0 2 5 8 13 till
"""


def _model():
    return MODEL + f"def file : CodeImage.File := {_intent(_table(), _words())}\n"


class IntentReadTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        build_lean_modules("SoraSwap.CodeIntentRead")

    def test_every_public_result_and_solver_flag(self):
        check_bundle(_model() + """
#guard numbers file (base market cfg viewer book 1 .main) == some [1]
#guard config file (base market cfg viewer book 2 .config) == some (1,3)
#guard query file market cfg viewer book 0 == some [1,1,80,23,2500,50,67,0,0,0]
#guard query file market cfg viewer book 1 == some [1,2,80,23,2500,50,67,1,25,20]
#guard query file market cfg viewer book 2 == some [1,3,80,23,2500,50,67,0,0,0]
#guard query file market cfg viewer book 3 == some [0,0,0,0,0,0,0,0,0,0]
#guard query file (fun _ => none) cfg other (exampleState 0 0 21 25 3 till) 1 ==
  query file market cfg viewer book 1
""", ROOT / "formal")

    def test_views_have_no_tentative_effects_and_read_fixed_fields(self):
        check_bundle(_model() + """
#guard [0,1,2,3].all fun i => [.main,.config,CodeIntentBlocks.Action.state].all fun method =>
  let f := base market cfg viewer book i method
  (preview file f).isNone && match inspect file f with
    | none => false
    | some r => (writes r.log).isEmpty && (packets r.log).isEmpty &&
        (method != .state || r.log == CodeIntentSpec.reads [10,37,9,5,6,7,8,42,38,39])
""", ROOT / "formal")

    def test_adaptive_observations_ignore_identities_and_balances(self):
        check_bundle(MODEL + """
example {x : CodePolicy.Loaded} (ok : CodeIntentImage.Checked x)
    (maker solver : Fin 4) (a b slot : Nat) (ledger : Ledger.State 4)
    (m : Registry) (plan : Plan 4) :
    collect x.file market cfg viewer book plan =
      collect x.file m cfg other (exampleState maker solver a b slot ledger) plan := by
  apply adaptive ok
  refine ⟨rfl,rfl,fun i => ?_⟩
  cases i with
  | zero => rfl
  | succ i =>
    cases i with
    | zero => rfl
    | succ i => cases i <;> rfl
example {x : CodePolicy.Loaded} (ok : CodeIntentImage.Checked x) :
    ¬ (∀ plan, collect x.file market cfg viewer book plan =
      collect x.file market {cfg with fees := 2} viewer book plan) := by
  intro all
  have seen := ((observations ok _ _ _ _ _ _ _ _).mp all).2.1
  exact (by decide : (3 : Fin 4) ≠ 2) seen
""", ROOT / "formal")


if __name__ == "__main__":
    unittest.main()
