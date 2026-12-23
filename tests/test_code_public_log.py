# SPDX-License-Identifier: Apache-2.0
"""Synthetic public-frame reconstruction, policy and offline scan examples."""
from pathlib import Path
import sys
import unittest

from lean_test_support import build_lean_modules

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
from check_asset_access import check_bundle

PRELUDE = """
import SoraSwap.CodeLogProtection
open SoraSwap SoraSwap.CodePublicFrame SoraSwap.CodePublicLog
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

def dict : Reader 2 :=
  ⟨fun a => if a = "unit" then some 7 else none,
   fun s => if s = "a" then some 0 else if s = "b" then some 1 else none⟩
def emptyLedger : Ledger.State 2 := ⟨fun _ => .absent, fun _ => 0, fun _ _ => 0⟩
def create : Packet := (.register,some ["unit","SALE","fractional","once","example"])
def issue : Packet := (.mint,some ["a","unit","5"])
def pay : Packet := (.transfer,some ["a","b","unit","3","shared"])
def destroy : Packet := (.burn,some ["b","unit","1"])
def showState (xs : List Packet) := (reconstruct dict emptyLedger xs).map fun s =>
  (s.policy 7, s.supply 7, s.balance 7 0, s.balance 7 1, s.supply 6)
"""


def _check(body):
    check_bundle(PRELUDE + body, ROOT / "formal")


class CodePublicLogTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        build_lean_modules("SoraSwap.CodeLogProtection", "SoraSwap.CredentialExamples")

    def test_reconstruction(self):
        _check("""
example : showState [create,issue,pay,destroy] =
    some (.closed,4*10^28,2*10^28,2*10^28,0) := by decide +kernel
example : showState [create,issue,pay,pay] = none := by decide +kernel
example : showState [create,issue,issue] = none := by decide +kernel
example : showState [create,issue,destroy,pay] = none := by decide +kernel
example : showState [create,pay] = none := by decide +kernel
example : extra create = ["SALE","fractional","once","example"] := by decide +kernel
example : extra pay = ["shared"] := by decide +kernel
example : extra destroy = [] := by decide +kernel
""")

    def test_extras_and_rejections(self):
        _check("""
def scopedPay : Packet := (.transfer,some ["a","b","unit","3","other"])
example : showState [create,issue,pay] = showState [create,issue,scopedPay] := by decide +kernel
example : extra scopedPay ≠ extra pay := by decide +kernel
example : (recover dict (.mint,some ["a","other","1"])).isNone := by decide +kernel
example : (recover dict (.transfer,some ["a","b","unit","3"])).isNone := by decide +kernel
example : (recover dict (.burn,some ["unknown","unit","1"])).isNone := by decide +kernel
example : (recover dict (.burn,some ["a","unit","-1"])).isNone := by decide +kernel
example : (recover dict (.register,none)).isNone := by decide +kernel
""")

    def test_synthetic_idle_key_and_scan_coverage(self):
        # Only the test population is used. No wallet, credential file or live signer.
        check_bundle("import SoraSwap.CredentialExamples\n" + PRELUDE + """
open SoraSwap.CodeLogProtection
def credentials : ClientEcho.Credentials :=
  ⟨none,none,[SigningKeys.encode .secret true (CredentialExamples.users.secret 2)]⟩
def scan (k : ClientEcho.Credentials) (args : List Packet) :=
  PrivateCoverage.scan ⟨id,id,id⟩ k (p := CredentialExamples.users) [] [2] [] (chunks args)
def piece := String.ofList (List.replicate 16 'V')
example : scan credentials [create,issue,pay,destroy] = true := by decide +kernel
example : scan ⟨none,none,[]⟩ [pay] = false := by decide +kernel
example : scan credentials [(.mint,some [piece,piece,"1"])] = false := by decide +kernel
example : scan credentials [(.transfer,some ["a","b","unit","3",piece]),
                            (.burn,some [piece,"unit","1"])] = false := by decide +kernel
""", ROOT / "formal")

    def test_synthetic_payment_signer(self):
        check_bundle("import SoraSwap.CredentialExamples\n" + PRELUDE + """
open SoraSwap.CodeLogProtection
def active : ClientEcho.Credentials :=
  ⟨none,none,[SigningKeys.encode .secret true (CredentialExamples.users.secret 0)]⟩
def paymentScan (k : ClientEcho.Credentials) (scope : String) :=
  Checked ⟨id,id,id⟩ k [] [] ⟨fun _ => "unit",fun a => if a = 0 then "a" else "b"⟩
    SharedCheckExamples.opening CredentialExamples.payment
    [(.transfer,some ["a","b","unit","1",scope])]
example : paymentScan active "shared" := by unfold paymentScan Checked; decide +kernel
example : ¬ paymentScan ⟨none,none,[]⟩ "shared" := by unfold paymentScan Checked; decide +kernel
example : ¬ paymentScan active (SigningKeys.encode .secret true (CredentialExamples.users.secret 0)) := by
  unfold paymentScan Checked
  decide +kernel
""", ROOT / "formal")

    def test_cross_field_and_cross_event_text(self):
        _check(r"""
open SoraSwap.CodeLogProtection
def seen (text : String) (xs : List Packet) :=
  ClientEcho.Projection.passed ⟨id,id,id⟩ ⟨none,none,[text]⟩ (chunks xs)
example : seen "withheld" [create,issue,pay,destroy] = true := by decide +kernel
example : seen "abunit" [pay] = false := by decide +kernel
example : seen "sharedb" [pay] = true := by decide +kernel
example : seen "sharedb" [pay,destroy] = false := by decide +kernel
example : seen "sharedb" [destroy,pay] = true := by decide +kernel
example : seen "shared" [(.mint,some ["s\\u0068","ared","2"])] = false := by decide +kernel
""")


if __name__ == "__main__":
    unittest.main()
