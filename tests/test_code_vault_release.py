# SPDX-License-Identifier: Apache-2.0
"""Concrete disclosure, noninterference and whole-stream signer coverage."""
from pathlib import Path
import unittest

from lean_test_support import build_lean_modules
from test_code_vault_commit import MODEL
from test_code_vault_image import _table, _vault, _words
from check_asset_access import check_bundle

ROOT = Path(__file__).resolve().parents[1]
IMPORTS = """
import SoraSwap.CodeVaultRelease
import SoraSwap.PermitFunding
"""
COMMON = """
open CodeVaultReceipt (Receipt report observe)
open CodeVaultRelease (Chunks release)
open PermitFunding (people)
open ClientEcho (utf8 Credentials)
def key := SigningKeys.encode .secret true (people.secret 0)
def creds (extra : List String) : Credentials := ⟨none,none,key :: extra⟩
def sentEvents := [SignerTimeline.Event.send (p := people) 0 (.browser BrowserExample.delivery)]
def codecs : ResponseTokens.Codecs := ⟨id,id,id⟩
def frame (ss : List String) : Chunks := ss.map fun s => (true,utf8 s)
def showRow (r : Receipt 3) : Chunks :=
  frame ["vault",toString r.payments.length,toString r.publications.length,"end"]
def capture (a : Fin 3) := report manager z cfg ready a (.claim 2)
"""


class VaultReleaseTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        build_lean_modules("SoraSwap.CodeVaultRelease", "SoraSwap.PermitFunding")
        cls.subject = IMPORTS + MODEL + f"def manager : CodeImage.File := {_vault(_table(), _words())}\n" + COMMON

    def test_claim_observations_and_denied_admission(self):
        check_bundle(self.subject + """
#guard (capture 0).map (·.publications) == some [.account 0,.account 0,.account 1,.account 0,
  .asset 10,.quantity 10,.scope 0]
#guard (capture 2).map (·.publications) == some [.account 0,.account 2,.table 2]
#guard (capture 2).map (·.trace.final) == some (.aborted 2 17)
#guard (capture 2).map (·.payments.length) == some 0
#guard (capture 0).map (·.payments.length) == some 1
#guard (observe manager z cfg grant ready 0 (.claim 2)).2
#guard !(observe manager z cfg (fun _ _ => false) ready 0 (.claim 2)).2
#guard (report manager z cfg paid 0 (.claim 2)).map (·.trace.final) == some (.aborted 2 18)
""", ROOT / "formal")

    def test_unrelated_record_and_ledger(self):
        check_bundle(IMPORTS + MODEL + """
def changed : Book 3 4 := ⟨{ready.state with
  ledger := till
  request := fun i => if i = 1 then some ⟨2,999,234⟩ else ready.state.request i},
  CodeVaultIndex.empty⟩
example {x} (ok : CodeVaultImage.Checked x) :
    CodeVaultReceipt.report x.file z cfg ready 0 (.claim 2) =
    CodeVaultReceipt.report x.file z cfg changed 0 (.claim 2) := by
  rw [CodeVaultPrivacy.disclosure ok (layout ready.state),
    CodeVaultPrivacy.disclosure ok (layout changed.state)]
  rfl
example : CodeVaultPrivacy.mask ready 0 (.request 2 1) =
    CodeVaultPrivacy.mask changed 0 (.request 2 1) := rfl
""", ROOT / "formal")

    def test_combined_output(self):
        check_bundle(self.subject + """
def publish (c : Credentials) (ts : List String) (post : Chunks := frame ["tail"]) :=
  release manager z cfg ready 0 (.claim 2) showRow (frame ["head"]) post
    codecs c sentEvents [] ts
#guard publish (creds []) [] == some (frame ["head","vault","1","7","end","tail"])
#guard (publish ⟨none,none,[]⟩ []).isNone
#guard (publish (creds []) ["not-covered"]).isNone
#guard ["headvault","vault17","endtail"].all (fun t => (publish (creds [t]) [t]).isNone)
#guard (publish (creds []) [] [(true,(utf8 key).take 19),(true,(utf8 key).drop 19)]).isNone
""", ROOT / "formal")


if __name__ == "__main__":
    unittest.main()
