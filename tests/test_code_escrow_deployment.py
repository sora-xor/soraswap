# SPDX-License-Identifier: Apache-2.0
"""From a fresh escrow deployment through checked storage and ledger histories."""
from pathlib import Path
import unittest

from lean_test_support import build_lean_modules
from test_code_escrow_init import ARTIFACT, _initializer
from check_asset_access import check_bundle
from check_code_flow import image

ROOT = Path(__file__).resolve().parents[1]
MODEL = """
import SoraSwap.CodeEscrowDeployment
open SoraSwap
open CodeEscrowDeployment (Host Installed request decode deploy after readAccount)
open CodeEscrowInit (permission)
open CodeEscrowHistory (Attempt accepted key)
open CodeEscrowSelect (Frame base)
open CodeEscrowRead (config query)
set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 30000000

def template : Escrow.Config 4 := ⟨3,0,fun _ => 1,by simp⟩
def till : Ledger.State 4 :=
  ⟨fun _ => .unlimited,fun a => if a = 10 then 80 else 0,
    fun a i => if a ≠ 10 then 0 else if i = 0 then 75 else if i = 1 then 5 else 0⟩
theorem backed : Ledger.Backed till := by
  intro a
  by_cases h : a = 10 <;> simp [till,h] <;> decide +kernel
def host : Host 4 :=
  ⟨fun cell acct => cell == .lit 22 && acct == 1,
   fun target token => target == 3 && token == permission⟩
def ctx (who : Fin 4) : EscrowExecution.Context 4 := ⟨who,12,true,none,none,fun _ _ => true⟩
def trigger (i : Nat) := {ctx 3 with eventId := some i,eventCode := some 42}
def attempts : List (Attempt 4) :=
  [⟨ctx 0,99,.openEscrow 2 10 0 0 42⟩,⟨ctx 0,4,.openEscrow 2 10 7 12 42⟩,
   ⟨ctx 0,5,.openEscrow 2 10 13 12 42⟩,⟨trigger 4,4,.trigger⟩,
   ⟨ctx 0,4,.cancel⟩,⟨trigger 4,5,.trigger⟩]
"""


def _model():
    return MODEL + f"def image : CodeImage.File := {_initializer()}\n"


class EscrowDeploymentTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        build_lean_modules("SoraSwap.CodeEscrowDeployment")

    @unittest.skipUnless(ARTIFACT.is_file(), "no retained ConditionalEscrow image")
    def test_retained_file_supports_every_future_batch(self):
        proof = image(0, "escrow.conditional_escrow", ARTIFACT.read_bytes())
        check_bundle(MODEL + "\nopen CodeImage\n" + proof.source + """
def loaded : CodePolicy.Loaded := ⟨raw0,roots0,certified0⟩
theorem writers : CodeEscrowImage.Checked loaded := by
  refine ⟨rfl,fun m => CodeEscrowImage.rooted ?_,?_,?_,?_,?_,?_⟩
  · cases m <;> decide +kernel
  all_goals decide +kernel
theorem bundle : CodeEscrowInit.Bundle [loaded] := by
  intro x member _
  obtain rfl := List.mem_singleton.mp member
  exact ⟨writers,CodeEscrowInit.checked (by decide +kernel)⟩
example : ∃ d, deploy loaded.file host template 3 1 till = some d ∧
    d.config.custody = 1 ∧ d.recipient = 3 ∧ d.right = permission ∧
    d.state = EscrowExecution.Projection.initial till ∧
    (∀ frames : List (Frame 4), readAccount (n := 4) 3 1 (after loaded.file frames) = some 1) ∧
    ∀ xs, let result := CodeEscrowBatch.run loaded.file d.config d.state xs
          CodeEscrowDeployment.Maintained loaded.file d.config 1 till xs result.1 result.2 :=
  CodeEscrowDeployment.verified (x := loaded) (host := host) (authority := 3) (vault := 1)
    bundle (by simp) rfl rfl rfl template backed
""", ROOT / "formal")

    def test_constructor_rejects_symbolic_substitution_and_unmatched_publications(self):
        check_bundle(_model() + """
open CodeEscrowMachine (Event Cell)
def run := decode image (n := 4) 3 1
def effects (v who token : Cell) : List Event :=
  [.write (.lit 22) (.encoded 15 v),.publish who,.publish token]
#guard request image (n := 4) 3 1 == some ⟨1,3,permission⟩
#guard run (CodeEscrowInit.events,.authority,.lit 30) == some ⟨1,3,permission⟩
#guard (run (CodeEscrowInit.events,.taker,.lit 30)).isNone
#guard (run (CodeEscrowInit.events,.authority,.lit 31)).isNone
#guard (run (effects .taker .taker (.lit 30),.taker,.lit 30)).isNone
#guard (run (effects .taker .authority (.lit 31),.authority,.lit 31)).isNone
#guard (decode image (n := 4) 1 1 (effects .authority .authority (.lit 30),.authority,.lit 30)).isNone
#guard (run (CodeEscrowInit.events ++ [.write (.lit 22) .authority],.authority,.lit 30)).isNone
#guard (run (CodeEscrowInit.events.reverse,.authority,.lit 30)).isNone
#guard (run (CodeEscrowInit.events.tail,.authority,.lit 30)).isNone
""", ROOT / "formal")

    def test_installation_needs_both_host_decisions_and_the_right_image(self):
        check_bundle(_model() + """
def install := deploy image host template
#guard (install 3 1 till).isSome && (install 1 3 till).isNone
#guard (install 3 0 till).isNone && (install 0 1 till).isNone
#guard (deploy image {host with grant := fun _ _ => false} template 3 1 till).isNone
#guard (deploy image {host with store := fun _ _ => false} template 3 1 till).isNone
#guard (deploy image {host with grant := fun _ token => token == "other"} template 3 1 till).isNone
-- A valid grant trace at an incorrectly named constructor entry is insufficient.
def wrong : CodeImage.File := """ + _initializer(name=b"wrong") + """
#guard request wrong (n := 4) 3 1 == some ⟨1,3,permission⟩
#guard (deploy wrong host template 3 1 till).isNone
#guard match install 3 1 till with
  | none => false
  | some d => d.config.custody == 1 && d.config.fees == template.fees &&
    d.recipient == 3 && d.right == permission &&
    d.state.ledger.balance 10 1 == 5 && (d.state.book 4).isNone &&
    config image (base d.config (ctx 0) d.state 4 .config) == some 1 &&
    query image d.config (ctx 2) d.state 4 == some [0,0,0,0,0,0]
""", ROOT / "formal")

    def test_constructor_write_survives_every_path_and_mixed_calls(self):
        check_bundle(_model() + """
open CodeEscrowDeployment (slot observations)
#guard slot none (CodeEscrowDecode.writes CodeEscrowInit.events ++
  observations image CodeEscrowSpec.paths) == some (.encoded 15 .taker)
#guard match deploy image host template 3 1 till with
  | none => false
  | some d =>
    let (last,bits) := CodeEscrowBatch.run image d.config d.state attempts
    let frames := [base d.config (ctx 3) last 5 .cancel,
      base d.config (trigger 5) last 5 .trigger,base d.config (ctx 2) last 4 .state]
    bits == [false,true,true,true,false,false] &&
    (accepted attempts bits).map key == [(4,false),(5,false),(4,true)] &&
    last.ledger.balance 10 0 == 55 && last.ledger.balance 10 1 == 18 &&
    last.ledger.balance 10 2 == 7 && last.ledger.supply 10 == 80 &&
    last.ledger.balance 10 1 == till.balance 10 1 + EscrowExecution.reserved last 10 [4,5] &&
    readAccount (n := 4) 3 1 (after image frames) == some 1 &&
    config image (base d.config (ctx 2) last 5 .config) == some 1 &&
    query image d.config (ctx 0) last 4 == some [1,7,12,42,2,12] &&
    query image d.config (ctx 0) last 5 == some [1,13,12,42,1,0]
""", ROOT / "formal")

    def test_exact_reserves_need_only_successful_ids(self):
        check_bundle(MODEL + """
example {x : CodePolicy.Loaded} (verified : CodeEscrowImage.Checked x) (d : Installed 4)
    (paid : deploy x.file host template 3 1 till = some d)
    (coin : Nat) (xs : List (Attempt 4)) (ids : List Nat) (distinct : ids.Nodup) :
    let (t,bits) := CodeEscrowBatch.run x.file d.config d.state xs
    (∀ a ∈ accepted xs bits, a.id ∈ ids) →
      EscrowExecution.Covered d.config t ∧ EscrowExecution.Separate d.config t ∧
      Ledger.Backed t.ledger ∧ t.ledger.supply = till.supply ∧
      t.ledger.balance coin 1 = till.balance coin 1 + EscrowExecution.reserved t coin ids := by
  have result := CodeEscrowDeployment.batch verified paid backed xs
  exact fun all => ⟨result.covered,result.separate,result.backed,result.supply,
    result.reserves coin ids distinct all⟩
""", ROOT / "formal")


if __name__ == "__main__":
    unittest.main()
