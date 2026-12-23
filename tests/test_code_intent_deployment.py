# SPDX-License-Identifier: Apache-2.0
"""Fresh router setup, atomic account stores and immutable routing accounts."""
from pathlib import Path
import unittest

from lean_test_support import build_lean_modules
from test_code_intent_image import ARTIFACT, _intent, _table, _words
from check_asset_access import check_bundle
from check_code_flow import image

ROOT = Path(__file__).resolve().parents[1]
MODEL = """
import SoraSwap.CodeIntentDeployment
open SoraSwap CodeIntentDeployment
open CodeIntentHistory (Attempt run)
open CodeIntentSelect (Frame base Registry)
open CodeIntentRead (config query)
set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 30000000

def template : Escrow.Config 4 := ⟨3,0,fun _ => 1,by simp⟩
def market : Registry := fun _ => some none
def till : Ledger.State 4 :=
  ⟨fun _ => .unlimited,
   fun a => if a = 10 then 80 else if a = 11 then 40 else 0,
   fun a i => if a = 10 then (if i = 0 then 75 else if i = 1 then 5 else 0)
     else if a = 11 ∧ i = 2 then 40 else 0⟩
theorem backed : Ledger.Backed till := by
  intro a
  by_cases x : a = 10 <;> by_cases y : a = 11 <;> simp [till,x,y] <;> decide +kernel
def host : Host 4 :=
  ⟨fun cell acct => (cell == .lit 15 && acct == 1) || (cell == .lit 35 && acct == 3)⟩
def ctx (who : Fin 4) : EscrowExecution.Context 4 := ⟨who,12,true,none,none,fun _ _ => true⟩
def attempts : List (Attempt 4) :=
  [⟨ctx 0,4,.openIntent 10 11 32 6 2500 12 7⟩,⟨ctx 2,4,.fill 5⟩,⟨ctx 2,4,.fill 8⟩,
   ⟨ctx 0,4,.cancel⟩,⟨ctx 0,5,.openIntent 10 11 6 2 0 12 8⟩,⟨ctx 0,5,.cancel⟩]
"""


def _model():
    return MODEL + f"def file : CodeImage.File := {_intent(_table(), _words())}\n"


class IntentDeploymentTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        build_lean_modules("SoraSwap.CodeIntentDeployment")

    @unittest.skipUnless(ARTIFACT.is_file(), "no retained IntentSettlementRouter image")
    def test_retained_initialization_supports_any_history(self):
        proof = image(0, "intents.settlement_router", ARTIFACT.read_bytes())
        check_bundle(MODEL + "\nopen CodeImage\n" + proof.source + """
def loaded : CodePolicy.Loaded := ⟨raw0,roots0,certified0⟩
theorem checked : CodeIntentImage.Checked loaded := by
  refine ⟨rfl,fun m => CodeIntentImage.rooted ?_,?_,?_,?_,?_,?_⟩
  · cases m <;> decide +kernel
  all_goals decide +kernel
example : ∃ d, deploy loaded.file market host template (ctx 2) 1 3 till = some d ∧
    d.config.custody = 1 ∧ d.config.fees = 3 ∧ d.state = EscrowExecution.Projection.initial till ∧
    ∀ xs, let result := run d.config d.state xs
          Maintained loaded.file market d.config 1 3 till xs result.1 result.2 := by
  let d : Installed 4 := ⟨{template with custody := 1,fees := 3},EscrowExecution.Projection.initial till⟩
  have paid : deploy loaded.file market host template (ctx 2) 1 3 till = some d :=
    (admitted checked).mpr ⟨by decide,rfl,rfl,rfl⟩
  exact ⟨d,paid,rfl,rfl,rfl,batch checked paid backed⟩
""", ROOT / "formal")

    def test_init_binds_both_accounts_and_keeps_balances(self):
        check_bundle(_model() + """
#guard request file market template (ctx 0) 1 3 till == some (1,3)
#guard request file (fun _ => none) template (ctx 3) 3 1 till == some (3,1)
#guard (request file market template (ctx 0) 3 3 till).isNone
#guard [0,1,2,3].all fun who => match deploy file market host template (ctx who) 1 3 till with
  | none => false
  | some d => d.config.custody == 1 && d.config.fees == 3 &&
      d.state.ledger.balance 10 0 == 75 && d.state.ledger.balance 10 1 == 5 &&
      d.state.ledger.balance 11 2 == 40 && (d.state.book 4).isNone
#guard (deploy file market ⟨fun _ _ => true⟩ template (ctx 0) 3 3 till).isNone
#guard (deploy file market ⟨fun cell _ => cell == .lit 15⟩ template (ctx 0) 1 3 till).isNone
#guard (deploy file market ⟨fun cell _ => cell == .lit 35⟩ template (ctx 0) 1 3 till).isNone
""", ROOT / "formal")

    def test_symbolic_roles_reject_wrong_order_or_extra_effects(self):
        check_bundle(_model() + """
open CodeIntentMachine CodeIntentSpec
def frame := constructor market template (ctx 2) 1 3 till
def log := equal .vault .treasury
#guard decode frame (success (log ++ initWrites)) == some (1,3)
#guard [log,log ++ initWrites.reverse,log ++ initWrites.dropLast,
    log ++ [.write (.lit 15) (.encoded 16 .treasury),.write (.lit 35) (.encoded 16 .vault)],
    log ++ initWrites ++ [.payment 1768 44 []]].all fun events =>
  (decode frame (success events)).isNone
#guard (decode frame (abort (log ++ initWrites) 16)).isNone
""", ROOT / "formal")

    def test_later_requests_preserve_routing_and_config_view(self):
        check_bundle(_model() + """
def frame := constructor market template (ctx 2) 1 3 till
#guard match deploy file market host template (ctx 2) 1 3 till with
  | none => false
  | some d =>
    let result := run d.config d.state attempts
    let later := [CodeIntentBlocks.Action.create,.cancel,.fill,.state,.config,.main].map
      (base market d.config (ctx 0) result.1 4)
    result.2 == [true,false,true,false,true,true] &&
    result.1.ledger.balance 10 1 == 5 && result.1.ledger.balance 10 3 == 8 &&
    result.1.ledger.balance 10 2 == 24 && result.1.ledger.balance 11 0 == 8 &&
    after file frame later == (some (.encoded 16 .vault),some (.encoded 16 .treasury)) &&
    config file (base market d.config (ctx 0) result.1 5 .config) == some (1,3) &&
    query file market d.config (ctx 0) result.1 4 == some [1,2,32,6,2500,12,7,1,8,8]
""", ROOT / "formal")


if __name__ == "__main__":
    unittest.main()
