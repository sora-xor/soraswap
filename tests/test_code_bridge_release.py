# SPDX-License-Identifier: Apache-2.0
"""Concrete disclosure, noninterference and whole-stream signer coverage."""
from pathlib import Path
import unittest

from lean_test_support import build_lean_modules
from test_code_bridge_commit import _image
from check_asset_access import check_bundle

ROOT = Path(__file__).resolve().parents[1]
IMPORTS = """
import SoraSwap.CodeBridgeRelease
import SoraSwap.CodeBridgeScale
import SoraSwap.CodeBridgeReconcile
import SoraSwap.PermitFunding
"""
COMMON = """
open CodeBridgeReceipt (Receipt report observe)
open CodeBridgeRelease (Chunks release)
open PermitFunding (people)
open ClientEcho (utf8 Credentials)
def key := SigningKeys.encode .secret true (people.secret 0)
def creds (extra : List String) : Credentials := ⟨none,none,key :: extra⟩
def sentEvents := [SignerTimeline.Event.send (p := people) 0 (.browser BrowserExample.delivery)]
def codecs : ResponseTokens.Codecs := ⟨id,id,id⟩
def frame (ss : List String) : Chunks := ss.map fun s => (true,utf8 s)
def showRow (r : Receipt 4) : Chunks :=
  frame ["bridge",toString ((r.proposal.map (·.1.length)).getD 0),toString r.publications.length,"end"]
def cfg : BridgePosted.Manager 4 :=
  ⟨"bridge",false,true,1,10,7,catalog,controls,[7],fun _ => none,toString,by simp,fun _ => true⟩
def funded := commit image compact catalog controls grant start (send 4 5 11)
def state : BridgePosted.State 4 := ⟨funded,fun _ => none⟩
def action := BridgePosted.Action.relay (recv 5 1 6 2)
def capture := report image compact cfg state 3
"""


class BridgeReleaseTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        build_lean_modules("SoraSwap.CodeBridgeRelease", "SoraSwap.CodeBridgeScale",
                           "SoraSwap.CodeBridgeReconcile", "SoraSwap.PermitFunding")
        cls.subject = IMPORTS + _image() + COMMON

    def test_concrete_publications_and_rejected_admission(self):
        check_bundle(self.subject + """
def denied := BridgePosted.Action.relay (n := 4) ⟨5,1,6,.receive 0 2⟩
#guard (capture action).map (·.publications) == some [.account 3,.account 3,.account 2,
  .account 1,.account 1,.account 2,.account 1,.account 2,.asset 10,.quantity 6,.scope 0]
#guard (capture denied).map (·.publications) == some [.account 3,.account 0,.table 5]
#guard (capture denied).map (·.trace.final) == some (.aborted 5 3)
#guard ((capture denied).bind (·.proposal)).isNone
#guard ((capture action).bind (·.proposal)).map (fun p => (p.1.length,p.2)) == some (1,none)
#guard (observe image compact cfg grant state 3 action).2
#guard !(observe image compact cfg deny state 3 action).2
#guard ((capture (.relay (recv 5 1 6 1))).bind (·.proposal)).map (·.1.length) == some 0
#guard (report image compact cfg state 0 (.register 8 20 81 28)).map (·.publications) ==
  some [.account 0,.account 1,.account 0,.account 1,.account 0,.account 1,.asset 10,.quantity 7,.scope 0]
""", ROOT / "formal")

    def test_duplicate_records_and_ledger_are_hidden(self):
        check_bundle(self.subject + """
def first : BridgePosted.State 4 :=
  ⟨{start with outbound := fun _ => some ⟨5,0,75,8,4⟩},fun _ => some ⟨10,0,0,1,10⟩⟩
def other : BridgePosted.State 4 :=
  ⟨{start with
    outbound := fun _ => some ⟨4,1,15,99,3⟩
    ledger := {till with balance := fun _ _ => 0}
    consumed := fun _ => true},fun _ => some ⟨20,3,11,24,1⟩⟩
example {x} (ok : CodeBridgeImage.Checked x) :
    report x.file compact cfg first 0 (.relay (send 4 5 1)) =
      report x.file compact cfg other 0 (.relay (send 4 5 1)) ∧
    report x.file compact cfg first 0 (.register 8 20 81 28) =
      report x.file compact cfg other 0 (.register 8 20 81 28) := by
  simp only [CodeBridgePrivacy.disclosure ok]
  exact ⟨rfl,rfl⟩
""", ROOT / "formal")

    def test_same_burn_requires_one_payout_and_exact_retirement(self):
        check_bundle(self.subject + """
open CodeBridgeReconcile (Credit reconcile)
def native : Credit := ⟨11,10,7⟩
def retire := recv 5 11 7 1
def compare := reconcile image compact catalog controls grant funded
#guard compare retire native
#guard !(compare retire {native with message := 19})
#guard !(compare retire {native with coin := 20})
#guard !(compare retire {native with units := 8})
#guard !(compare (recv 5 11 7 2) native)
#guard !(compare (recv 6 11 7 1) {native with coin := 20})
#guard !(compare (send 5 11 7) native)
#guard !(compare (recv 5 11 12 1) {native with units := 12})
def done := commit image compact catalog controls grant funded retire
#guard done.locked 7 == 4 && done.consumed 11
#guard !(reconcile image explicit catalog controls grant done retire native)
""", ROOT / "formal")

    def test_inexact_mint_and_fee_leave_no_records(self):
        check_bundle(self.subject + """
def strict := LedgerScale.checked (fun _ => 27) grant
def issue := recv 6 12 7 2
#guard (execute image compact catalog controls grant start issue).isSome
#guard !(commit image compact catalog controls strict start issue).consumed 12
#guard (execute image compact catalog controls strict start (recv 6 12 10 2)).isSome
#guard (CodeBridgeListing.execute image strict book offer).isNone
#guard (CodeBridgeListing.execute image strict book {offer with fee := 10}).isSome
""", ROOT / "formal")

    def test_decoded_text_binary_keys_and_incomplete_coverage(self):
        check_bundle(self.subject + r"""
def output (c : Credentials) (ts : List String) (extra : Chunks) :=
  release image compact cfg state 3 action showRow [] extra codecs c sentEvents [] ts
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
def idle (c : Credentials) := release image compact cfg state 3 action showRow [] []
  codecs c (p := people) [] [0] []
#guard (idle (creds [])).isSome && (idle ⟨none,none,[]⟩).isNone
#guard (release image compact cfg state 3 action showRow [] [] codecs (creds [])
  (.exposeKey 0 :: sentEvents) [] []).isNone
""", ROOT / "formal")

    def test_combined_output(self):
        check_bundle(self.subject + """
def publish (c : Credentials) (ts : List String) (post : Chunks := frame ["tail"]) :=
  release image compact cfg state 3 action showRow (frame ["head"]) post
    codecs c sentEvents [] ts
#guard publish (creds []) [] == some (frame ["head","bridge","1","11","end","tail"])
#guard (publish ⟨none,none,[]⟩ []).isNone
#guard (publish (creds []) ["not-covered"]).isNone
#guard ["headbridge","bridge111","endtail"].all (fun t => (publish (creds [t]) [t]).isNone)
#guard (publish (creds []) [] [(true,(utf8 key).take 19),(true,(utf8 key).drop 19)]).isNone
""", ROOT / "formal")


if __name__ == "__main__":
    unittest.main()
