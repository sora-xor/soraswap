# SPDX-License-Identifier: Apache-2.0
"""Synthetic routed payment, atomic settlement and whole-receipt disclosure checks."""
from pathlib import Path
import sys
import unittest

from lean_test_support import build_lean_modules

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
from check_asset_access import check_bundle

PRELUDE = """
import SoraSwap.CodeRoutePrivacy
import SoraSwap.SwapPostedExamples
import SoraSwap.PermitFunding
open SoraSwap
open SoraSwap.SwapContinuityExamples (opening before fill middle)
open SoraSwap.SwapIntentExamples (amount received small)
open SoraSwap.SwapPostedExamples (router)
open SoraSwap.CodeRouteLedger (commit settle)
open SoraSwap.CodeRoutePrivacy (chunks stream visible)
open SoraSwap.CodeRouteRecord (Store head row events)
open SoraSwap.PermitFunding (people)
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000
set_option Elab.async false

def history : Store := fun c => if c = head then 41 else 713
def payment := CodeRouteApproval.expected before fill history 7331
"""

SCAN = PRELUDE + """
def names : CodePublicFrame.Names 3 :=
  ⟨fun a => if a = 10 then "BASE" else "QUOTE",
   fun i => if i = 0 then "alice" else if i = 1 then "vault" else "router"⟩

-- Use the synthetic browser event only to select the signer's credential.
def key := SigningKeys.encode .secret true (people.secret 0)
def grant (tokens : List String) : ClientEcho.Credentials := ⟨none,none,key :: tokens⟩
def passes (creds : ClientEcho.Credentials) (texts : List String) (scope : String) :=
  PrivateCoverage.scan ⟨id,id,id⟩ creds
    [SignerTimeline.Event.send (p := people) 0 (.browser BrowserExample.delivery)]
    [] texts (chunks names scope payment)

def crosses (token : String) :=
  !(chunks names "scope" payment).any (fun c => decide (List.IsInfix (ClientEcho.utf8 token) c.2))
    && !passes (grant [token]) [token] "scope"
"""


class CodeRouteReceiptTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        build_lean_modules("SoraSwap.CodeRoutePrivacy", "SoraSwap.SwapPostedExamples",
                           "SoraSwap.PermitFunding")

    def test_signer_coverage_and_scoped_receipt(self):
        check_bundle(SCAN + """
-- Four five-field transfers, twenty write fields, six event fields and the result.
example : (chunks names "scope" payment).length = 47 := by decide +kernel
example : passes (grant ["private"]) ["private"] "scope" = true := by decide +kernel
example : passes ⟨none,none,[]⟩ [] "scope" = false := by decide +kernel
example : passes (grant []) ["private"] "scope" = false := by decide +kernel
example : passes (grant []) [] key = false := by decide +kernel
""", ROOT / "formal")

    def test_scans_across_chunks(self):
        check_bundle(SCAN + r"""
-- Opposite sides of an asset leg, final scope to history head, block height
-- to event ordinal and record ID, and event direction to returned amount.
example : crosses "vaultBASE1.25" = true := by decide +kernel
example : crosses "scope1942" = true := by decide +kernel
example : crosses "7331042125" = true := by decide +kernel
example : crosses (toString small ++ "1" ++ toString received) = true := by decide +kernel
-- The first digit of the head field completes the escape at the scope boundary.
example : ¬ List.IsInfix (ClientEcho.utf8 "A942") (stream names "\\u004" payment) := by decide +kernel
example : passes (grant ["A942"]) ["A942"] "\\u004" = false := by decide +kernel
""", ROOT / "formal")

    def test_rejected_third_leg_and_successful_retry(self):
        check_bundle(PRELUDE + """
def denyPayout : Ledger.Admit 3 := fun _ op =>
  match op.action with
  | .transfer src _ _ => !(op.asset == 11 && src == 1)
  | _ => true
def firstTwo := payment.ops.take 2
def payout : Ledger.Op 3 := ⟨11,.transfer 1 2 received⟩
def interim := Ledger.commit denyPayout opening.ledger firstTwo
def accepted := commit router.inv.auth opening.ledger history (some payment)

example : payment.ops = router.inv.ops := by rfl
example : Ledger.run denyPayout opening.ledger firstTwo = some interim := by rfl
example : interim.balance 10 1 = amount := by rfl
example : Ledger.step denyPayout interim payout = none := by rfl
example : visible denyPayout opening.ledger history payment = none := by rfl
example : commit denyPayout opening.ledger history (some payment) = (opening.ledger,history) := by
  exact CodeRouteLedger.rollback (before := firstTwo) (op := payout)
    (after := payment.ops.drop 3) (t := interim) rfl rfl rfl

example : settle router.inv.auth opening.ledger history payment =
    some (payment,middle.ledger,CodeRouteRecord.commit history
      (CodeRouteApproval.record before fill 7331)) := by rfl
example : accepted.1 = middle.ledger := by rfl
example : accepted.1.balance 10 0 = amount ∧ accepted.1.balance 11 0 = received ∧
    accepted.1.balance 10 2 = 0 ∧ accepted.1.balance 11 2 = 0 := by decide +kernel
example : accepted.2 head = 42 ∧ row accepted.2 41 = row history 41 ∧
    row accepted.2 42 = ⟨0,1,amount,received,small,7331⟩ := by decide +kernel
example : events payment.history = [(0,[42,amount,received,small,1])] := by rfl
""", ROOT / "formal")
