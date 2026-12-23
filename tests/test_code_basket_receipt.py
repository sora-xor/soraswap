# SPDX-License-Identifier: Apache-2.0
"""Check receipt disclosures with the existing synthetic N3x signer and book."""
from pathlib import Path
import sys
import unittest

from lean_test_support import build_lean_modules

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
from check_asset_access import check_bundle

PRELUDE = """
import SoraSwap.CodeBasketProtection
import SoraSwap.N3xAuditExamples
open SoraSwap SoraSwap.N3xIntentExamples
open SoraSwap.PermitFunding (people)
open SoraSwap.N3xAuditExamples (delivery)
open SoraSwap.CodeBasketEval (expected)
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000
set_option Elab.async false

def names : CodePublicFrame.Names 3 :=
  ⟨fun a => "asset" ++ toString a,fun i => if i = 1 then "vault" else "user"⟩

def key := SigningKeys.encode .secret true (people.secret 0)
def grant (words : List String) : ClientEcho.Credentials := ⟨none,none,key::words⟩
def claimReceipt := expected (.claimFees 2) paidPlan
def passes (creds : ClientEcho.Credentials) (texts : List String) (scope : String) :=
  PrivateCoverage.scan ⟨id,id,id⟩ creds [SignerTimeline.Event.send (p := people) 0
    (.browser (delivery .claim))] [] texts (CodeBasketProtection.chunks names scope claimReceipt)
"""


class CodeBasketReceiptTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        build_lean_modules("SoraSwap.CodeBasketProtection", "SoraSwap.N3xAuditExamples")

    def test_coverage_and_credential(self):
        check_bundle(PRELUDE + """
example : passes (grant ["private"]) ["private"] "shared" = true := by decide +kernel
example : passes ⟨none,none,[]⟩ [] "shared" = false := by decide +kernel
example : passes (grant []) ["private"] "shared" = false := by decide +kernel
example : passes (grant []) [] key = false := by decide +kernel
""", ROOT / "formal")

    def test_sensitive_text_across_receipt_boundaries(self):
        check_bundle(PRELUDE + """
-- Adjacent account names, then scope and state writes, then the result.
example : passes (grant ["vaultuser"]) ["vaultuser"] "shared" = false := by decide +kernel
example : passes (grant ["shared30031"]) ["shared30031"] "shared" = false := by decide +kernel
example : passes (grant ["320500"]) ["320500"] "shared" = false := by decide +kernel
""", ROOT / "formal")
