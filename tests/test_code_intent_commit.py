# SPDX-License-Identifier: Apache-2.0
"""Execute the settlement router image, inspect host effects, and compare the projection."""
from pathlib import Path
import unittest

from lean_test_support import build_lean_modules
from test_code_intent_image import _intent, _table, _words
from check_asset_access import check_bundle

ROOT = Path(__file__).resolve().parents[1]
MODEL = """
import SoraSwap.CodeIntentBatch
open SoraSwap
open EscrowExecution (Call Context Result)
open CodeIntentCommit (execute commit proposal)
open CodeIntentExecution (inspect)
open CodeIntentDecode (parse packets writes edit)
open CodeIntentSelect (Registry input)
set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 20000000

deriving instance DecidableEq for Escrow.Kind
deriving instance DecidableEq for Escrow.Offer
deriving instance DecidableEq for Escrow.Outcome
deriving instance DecidableEq for Escrow.Receipt
deriving instance DecidableEq for Escrow.Row
deriving instance DecidableEq for Ledger.Action
deriving instance DecidableEq for Ledger.Op

def cfg : Escrow.Config 4 := ⟨1,3,fun a => if a = 10 then 10 else 1,by intro; split <;> decide⟩
def market : Registry := fun a => if a = 10 then some (some 27) else some none
def till : Ledger.State 4 :=
  ⟨fun _ => .unlimited,
   fun a => if a = 10 then 800 else if a = 11 then 100 else 0,
   fun a i => if a = 10 ∧ i = 0 then 800 else if a = 11 ∧ i = 2 then 90 else
     if a = 11 ∧ i = 3 then 10 else 0⟩
def start := EscrowExecution.Projection.initial till
def actor (who : Fin 4) (slot : Nat := 15) : Context 4 :=
  ⟨who,slot,true,none,none,fun _ _ => true⟩
def maker := actor 0 12
def solver := actor 2
def openAt (rate : Int) : Call 4 := .openIntent 10 11 260 6 rate 15 77
def offer := openAt 3333
def observe (s : Escrow.State 4) :=
  ((List.range 8).map s.book,[10,11].map fun coin =>
    (s.ledger.supply coin,(List.finRange 4).map (s.ledger.balance coin)))
def result (x : Result 4) := (observe x.state,x.receipt)
def trace (file : CodeImage.File) (m : Registry) (ctx : Context 4) (s : Escrow.State 4) (i : Nat) (op : Call 4) :=
  (input m cfg ctx s i op).bind (inspect file)
"""


def _image():
    return MODEL + f"def image : CodeImage.File := {_intent(_table(), _words())}\n" + """
def held := commit image market cfg maker start 4 offer
def matchesModel (ctx : Context 4) (s : Escrow.State 4) (i : Nat) (op : Call 4) :=
  (execute image market cfg ctx s i op).map result ==
    (EscrowExecution.Projection.execute .router cfg ctx s i op).map result
def refused (ctx : Context 4) (s : Escrow.State 4) (i : Nat) (op : Call 4) :=
  matchesModel ctx s i op && (execute image market cfg ctx s i op).isNone &&
    observe (commit image market cfg ctx s i op) == observe s
def sends (ctx : Context 4) (s : Escrow.State 4) (op : Call 4) :=
  (proposal image market cfg ctx s 4 op).map (·.ops)
"""


class IntentCommitTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        build_lean_modules("SoraSwap.CodeIntentBatch")

    def test_open_requires_permission_precision_and_signed_terms(self):
        check_bundle(_image() + """
#guard matchesModel maker start 4 offer
#guard held.book 4 == some ⟨⟨0,10,260,15,.intent 11 6 3333 77⟩,12,none⟩
#guard held.ledger.balance 10 0 == 540 && held.ledger.balance 10 1 == 260
#guard sends maker start offer == some [⟨10,.transfer 0 1 260⟩]
#guard trace image market maker start 4 offer ==
  some (CodeIntentSpec.spec (.create (.deposit true false)))
#guard refused maker held 4 offer && refused (actor 1) start 4 offer
#guard refused {maker with assetOps := false} start 4 offer
#guard (execute image market {cfg with custody := 3} maker start 4 offer).isNone
#guard [openAt (-1),openAt 10001,.openIntent 10 11 0 1 0 12 0,.openIntent 10 11 10 0 0 12 0,
   .openIntent 10 11 810 1 0 12 0,.openIntent 10 11 261 1 0 12 0,
   .openIntent 10 10 10 1 0 12 0,.openIntent 10 11 10 1 0 11 0,
   .openIntent 10 11 10 1 0 12 (-1),.openEscrow 2 10 50 15 2,.cancel,.fill 6].all
  (refused maker start 4)
""", ROOT / "formal")

    def test_fill_three_legs_exact_receipt_and_no_repeat(self):
        check_bundle(_image() + """
def paid := commit image market cfg solver held 4 (.fill 7)
#guard matchesModel solver held 4 (.fill 7)
#guard sends solver held (.fill 7) == some
  [⟨11,.transfer 2 0 7⟩,⟨10,.transfer 1 2 180⟩,⟨10,.transfer 1 3 80⟩]
#guard paid.book 4 == some ⟨⟨0,10,260,15,.intent 11 6 3333 77⟩,12,some ⟨2,15,.filled 7 80⟩⟩
#guard (execute image market cfg solver held 4 (.fill 7)).bind (·.receipt) ==
  some ⟨2,15,.filled 7 80⟩
#guard trace image market solver held 4 (.fill 7) ==
  some (CodeIntentSpec.spec (.fill (.settle true false .paid true .paid)))
#guard (List.finRange 4).map (paid.ledger.balance 10) == [540,0,180,80]
#guard (List.finRange 4).map (paid.ledger.balance 11) == [7,0,83,10]
#guard paid.ledger.supply 10 == 800 && paid.ledger.supply 11 == 100
#guard refused solver paid 4 (.fill 7) && refused maker paid 4 .cancel && refused maker paid 4 offer
#guard refused solver held 4 (.fill 5) && refused (actor 2 16) held 4 (.fill 7)
#guard refused {solver with assetOps := false} held 4 (.fill 7) && refused (actor 1) held 4 (.fill 7)
""", ROOT / "formal")

    def test_cancellation_returns_locked_amount_to_owner(self):
        check_bundle(_image() + """
def late := actor 0 99
def cancelled := commit image market cfg late held 4 .cancel
#guard matchesModel late held 4 .cancel
#guard sends late held .cancel == some [⟨10,.transfer 1 0 260⟩]
#guard cancelled.book 4 ==
  some ⟨⟨0,10,260,15,.intent 11 6 3333 77⟩,12,some ⟨0,99,.cancelled⟩⟩
#guard cancelled.ledger.balance 10 1 == 0 && cancelled.ledger.balance 10 0 == 800
#guard refused solver held 4 .cancel && refused {maker with assetOps := false} held 4 .cancel
#guard refused maker cancelled 4 .cancel && refused solver cancelled 4 (.fill 9)
#guard refused maker held 4 .refund && refused maker held 4 .trigger
""", ROOT / "formal")

    def test_scale_source_and_missing_definition(self):
        check_bundle(_image() + """
def missingInput : Registry := fun a => if a = 10 then none else market a
def missingOutput : Registry := fun a => if a = 11 then none else market a
def coarse : Registry := fun _ => some (some 27)
def defaults : Registry := fun _ => some none
#guard trace image missingInput maker start 4 offer == some (CodeIntentSpec.spec (.create .missing))
#guard trace image missingInput solver held 4 (.fill 7) == some (CodeIntentSpec.spec (.fill .missing))
#guard trace image missingOutput solver held 4 (.fill 7) ==
  some (CodeIntentSpec.spec (.fill (.missingOutput true)))
#guard trace image coarse solver held 4 (.fill 7) ==
  some (CodeIntentSpec.spec (.fill (.badOutput true true)))
#guard [missingInput,missingOutput,coarse].all fun reg =>
  (execute image reg cfg solver held 4 (.fill 7)).isNone &&
  observe (commit image reg cfg solver held 4 (.fill 7)) == observe held
#guard trace image coarse solver held 4 (.fill 10) ==
  some (CodeIntentSpec.spec (.fill (.settle true true .paid true .paid)))
#guard trace image defaults maker start 4 offer ==
  some (CodeIntentSpec.spec (.create (.deposit false false)))
#guard trace image defaults solver held 4 (.fill 7) ==
  some (CodeIntentSpec.spec (.fill (.settle false false .paid true .paid)))
#guard (proposal image defaults cfg solver held 4 (.fill 7)).map (·.ops) == some
  [⟨11,.transfer 2 0 7⟩,⟨10,.transfer 1 2 174⟩,⟨10,.transfer 1 3 86⟩]
""", ROOT / "formal")

    def test_exact_image_and_batch_match_projection_and_journal(self):
        check_bundle(_image() + """
open CodeIntentHistory (Attempt accepted)
example : CodeIntentBlocks.load image = CodeIntentBlocks.known := by decide +kernel
example : CodeIntentSelect.Consistent market cfg := by
  intro a
  by_cases same : a = 10 <;> simp [market,cfg,CodeIntentSelect.tick,same]
def noFee := {solver with auth := fun l _ => l.balance 10 1 == 260}
def attempts : List (Attempt 4) :=
  [⟨maker,4,offer⟩,⟨maker,5,openAt 0⟩,⟨maker,5,.cancel⟩,⟨noFee,4,.fill 7⟩,
   ⟨solver,4,.fill 7⟩,⟨maker,4,.cancel⟩,⟨solver,5,.fill 7⟩]
def batch := CodeIntentBatch.run image market cfg start attempts
def ordinary := CodeIntentHistory.run cfg start attempts
#guard batch.2 == [true,true,true,false,true,false,false]
#guard observe batch.1 == observe ordinary.1 && batch.2 == ordinary.2
#guard CodeIntentHistory.packets cfg batch.1 (accepted attempts batch.2) ==
  [⟨10,.transfer 0 1 260⟩,⟨10,.transfer 0 1 260⟩,⟨10,.transfer 1 0 260⟩,
   ⟨11,.transfer 2 0 7⟩,⟨10,.transfer 1 2 180⟩,⟨10,.transfer 1 3 80⟩]
example {x : CodePolicy.Loaded} {ctx : Context 4} {s : Escrow.State 4}
    {i : Nat} {op : Call 4} {out : Result 4} (ok : CodeIntentImage.Checked x)
    (valid : CodeIntentHistory.Local s)
    (paid : execute x.file market cfg ctx s i op = some out) :
    ctx.assetOps ∧ Ledger.run ctx.auth s.ledger (EscrowJournal.record cfg out.state i) =
      some out.state.ledger := by
  obtain ⟨_,_,_,_,_,_,_,recorded,ran⟩ := CodeIntentJournal.recorded ok valid paid
  exact ⟨(CodeIntentCommit.applied paid).1,by rw [← recorded]; exact ran⟩
""", ROOT / "formal")

    def test_zero_full_and_aliased_legs(self):
        check_bundle(_image() + """
def full := commit image market cfg maker start 4 (openAt 10000)
def zero := commit image market cfg maker start 4 (openAt 0)
#guard sends solver full (.fill 6) == some [⟨11,.transfer 2 0 6⟩,⟨10,.transfer 1 3 260⟩]
#guard sends maker full (.fill 6) == some [⟨10,.transfer 1 3 260⟩]
#guard sends maker zero (.fill 6) == some [⟨10,.transfer 1 0 260⟩]
#guard sends (actor 3) held (.fill 7) == some
  [⟨11,.transfer 3 0 7⟩,⟨10,.transfer 1 3 180⟩,⟨10,.transfer 1 3 80⟩]
#guard (commit image market cfg (actor 3) held 4 (.fill 7)).ledger.balance 10 3 == 260
#guard (commit image market cfg maker zero 4 (.fill 6)).ledger.balance 11 0 == 0
#guard matchesModel solver full 4 (.fill 6) && matchesModel maker zero 4 (.fill 6)
#guard refused (actor 1) full 4 (.fill 7)
""", ROOT / "formal")

    def test_rollback_if_any_payment_is_denied(self):
        check_bundle(_image() + """
def noOutput := {solver with auth := fun _ _ => false}
def noNet := {solver with auth := fun l _ => l.balance 11 0 == 0}
def noFee := {solver with auth := fun l _ => l.balance 10 1 == 260}
#guard [noOutput,noNet,noFee].all fun ctx =>
  (sends ctx held (.fill 7)).isSome && refused ctx held 4 (.fill 7)
#guard match Ledger.run noFee.auth held.ledger
    [⟨11,.transfer 2 0 7⟩,⟨10,.transfer 1 2 180⟩] with
  | none => false
  | some t => t.balance 11 0 == 7 && t.balance 10 1 == 80 && t.balance 10 2 == 180 &&
    (Ledger.step noFee.auth t ⟨10,.transfer 1 3 80⟩).isNone
#guard refused solver held 4 (.fill 91)
#guard refused {maker with auth := fun _ _ => false} held 4 .cancel
#guard refused {maker with auth := fun _ _ => false} start 4 offer
#guard (commit image market cfg noFee held 4 (.fill 7)).book 4 == held.book 4
""", ROOT / "formal")


if __name__ == "__main__":
    unittest.main()
