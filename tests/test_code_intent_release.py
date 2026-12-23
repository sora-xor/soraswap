# SPDX-License-Identifier: Apache-2.0
"""Concrete disclosure, noninterference and whole-stream signer coverage."""
from pathlib import Path
import unittest

from lean_test_support import build_lean_modules
from test_code_intent_commit import _image
from check_asset_access import check_bundle

ROOT = Path(__file__).resolve().parents[1]
IMPORTS = """
import SoraSwap.CodeIntentAdaptive
import SoraSwap.CodeIntentRead
import SoraSwap.PermitFunding
"""
COMMON = """
open CodeIntentReceipt (Receipt report)
open CodeIntentRelease (Chunks release)
open PermitFunding (people)
open ClientEcho (utf8 Credentials)
def key := SigningKeys.encode .secret true (people.secret 0)
def creds (extra : List String) : Credentials := ⟨none,none,key :: extra⟩
def sentEvents := [SignerTimeline.Event.send (p := people) 0 (.browser BrowserExample.delivery)]
def codecs : ResponseTokens.Codecs := ⟨id,id,id⟩
def frame (ss : List String) : Chunks := ss.map fun s => (true,utf8 s)
def showRow (r : Receipt 4) : Chunks :=
  frame ["router",toString ((r.proposal.map (·.length)).getD 0),toString r.publications.length,"end"]
def ready := {CodeIntentSelect.base market cfg solver held 4 .fill with amountOut := 12}
def capture := report image ready
"""


class IntentReleaseTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        build_lean_modules("SoraSwap.CodeIntentAdaptive", "SoraSwap.PermitFunding")
        cls.subject = IMPORTS + _image() + COMMON

    def test_exact_disclosures_even_on_abort(self):
        check_bundle(self.subject + """
open CodeIntentReceipt (Item)
#guard capture.map (·.proposal) == some (sends solver held (.fill 12))
#guard capture.map (·.publications) == some [
  .account 2,.account 1,.asset 10,.integer 3333,.asset 11,.account 2,.account 0,
  .account 2,.account 0,.account 2,.account 0,.asset 11,.quantity 12,.scope 0,
  .account 1,.account 2,.account 1,.account 2,.asset 10,.quantity 180,.scope 0,
  .account 1,.account 3,.account 1,.account 3,.asset 10,.quantity 80,.scope 0]
def bad := report image {ready with fees := 1}
#guard bad.map (·.trace.final) == some (.aborted 3 16)
#guard (bad.bind (·.proposal)).isNone
#guard bad.map (fun r => (packets r.trace.log).length) == some 2
#guard bad.map (fun r => writes r.trace.log) == some []
#guard bad.map (fun r => r.publications.take 21) == capture.map (fun r => r.publications.take 21)
#guard bad.bind (fun r => r.publications.getLast?) == some (.table 3)
""", ROOT / "formal")

    def test_hidden_and_exposed_fields(self):
        check_bundle(self.subject + """
def one := {ready with row := some ⟨⟨0,10,260,15,.intent 11 6 3333 77⟩,12,none⟩}
def two := {ready with row := some ⟨⟨0,10,260,15,.intent 11 6 3333 81⟩,14,none⟩}
def revised := {ready with row := some ⟨⟨0,10,260,16,.intent 13 15 9999 1⟩,1,none⟩}
def cancel (f : CodeIntentSelect.Frame 4) := {f with method := .cancel,caller := 0}
def create (f : CodeIntentSelect.Frame 4) := {f with method := .create}
example {x} (ok : CodeIntentImage.Checked x) :
    report x.file one = report x.file two ∧
    report x.file (cancel one) = report x.file (cancel revised) ∧
    report x.file (create one) = report x.file (create revised) := by
  simp only [CodeIntentPrivacy.disclosure ok]
  exact ⟨rfl,rfl,rfl⟩
#guard (report image revised).map (·.trace.final) == some (.aborted 3 11)
#guard (CodeIntentRead.publicRow one.row)[6]? == some 77
#guard (CodeIntentRead.publicRow two.row)[6]? == some 81
def denied := {solver with auth := fun _ _ => false}
def call (ctx : Context 4) := CodeIntentPrivacy.observe image market cfg ctx held 4 (.fill 12)
#guard (call solver).2 && !(call denied).2
#guard (call solver).1.map (·.publications) == (call denied).1.map (·.publications)
#guard (call solver).1.bind (·.proposal) == (call denied).1.bind (·.proposal)
""", ROOT / "formal")

    def test_decoded_text_binary_keys_and_incomplete_coverage(self):
        check_bundle(self.subject + r"""
def output (c : Credentials) (ts : List String) (extra : Chunks) :=
  release image ready showRow [] extra codecs c sentEvents [] ts
def escaped := frame ["\\u0","041tail"]
def token := "endAtail"
def raw := ((frame ["end"] ++ escaped).map Prod.snd).flatten
example : ¬ List.IsInfix (utf8 token) raw ∧ List.IsInfix (utf8 token) (OutputEscapes.decode raw) :=
  by decide +kernel
#guard (output (creds []) [] escaped).isSome
#guard (output (creds [token]) [token] escaped).isNone
def binary := SigningBoundary.der (people.secret 0)
def splitKey : Chunks := [(true,binary.take 23),(true,binary.drop 23)]
#guard (output (creds []) [] splitKey).isNone
#guard (output (creds []) [] [(false,[])]).isNone
def idle (c : Credentials) := release image ready showRow [] []
  codecs c (p := people) [] [0] []
#guard (idle (creds [])).isSome && (idle ⟨none,none,[]⟩).isNone
#guard (release image ready showRow [] [] codecs (creds [])
  (.exposeKey 0 :: sentEvents) [] []).isNone
""", ROOT / "formal")

    def test_combined_output(self):
        check_bundle(self.subject + """
def publish (c : Credentials) (ts : List String) (post : Chunks := frame ["tail"]) :=
  release image ready showRow (frame ["head"]) post
    codecs c sentEvents [] ts
#guard publish (creds []) [] == some (frame ["head","router","3","28","end","tail"])
#guard (publish ⟨none,none,[]⟩ []).isNone
#guard (publish (creds []) ["not-covered"]).isNone
#guard ["headrouter","router328","endtail"].all (fun t => (publish (creds [t]) [t]).isNone)
#guard (publish (creds []) [] [(true,(utf8 key).take 19),(true,(utf8 key).drop 19)]).isNone
""", ROOT / "formal")


if __name__ == "__main__":
    unittest.main()
