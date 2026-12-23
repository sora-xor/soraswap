# SPDX-License-Identifier: Apache-2.0
"""Concrete disclosure, noninterference and whole-stream signer coverage."""
from pathlib import Path
import unittest

from lean_test_support import build_lean_modules
from test_code_escrow_commit import _image
from check_asset_access import check_bundle

ROOT = Path(__file__).resolve().parents[1]
IMPORTS = """
import SoraSwap.CodeEscrowEvent
import SoraSwap.CodeEscrowRead
import SoraSwap.PermitFunding
"""
COMMON = """
open CodeEscrowReceipt (Receipt report)
open CodeEscrowRelease (Chunks release)
open PermitFunding (people)
open ClientEcho (utf8 Credentials)
def key := SigningKeys.encode .secret true (people.secret 0)
def creds (extra : List String) : Credentials := ⟨none,none,key :: extra⟩
def sentEvents := [SignerTimeline.Event.send (p := people) 0 (.browser BrowserExample.delivery)]
def codecs : ResponseTokens.Codecs := ⟨id,id,id⟩
def frame (ss : List String) : Chunks := ss.map fun s => (true,utf8 s)
def showRow (r : Receipt 4) : Chunks :=
  frame ["escrow",toString ((r.proposal.map (·.1.length)).getD 0),toString r.publications.length,"end"]
def manager : EscrowPosted.Manager 4 :=
  ⟨.escrow,"escrow",cfg,fun w => if w = "fred" then some 4 else none,
    fun _ => "fred",by intro w i h; split at h <;> grind,fun _ => 15,fun _ => none,fun _ => true⟩
def rawEvent := CodeEscrowEvent.bytes "fred" 42
def ready := CodeEscrowSelect.base cfg (delivered 4 42) held 4 .trigger
def capture := report image ready rawEvent
"""


class EscrowReleaseTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        build_lean_modules("SoraSwap.CodeEscrowEvent", "SoraSwap.CodeEscrowRead", "SoraSwap.PermitFunding")
        cls.subject = IMPORTS + _image() + COMMON

    def test_trigger_event_arguments_and_correlation(self):
        check_bundle(self.subject + r"""
open CodeEscrowEvent (parse bytes)
def pay := CodeEscrowEvent.execute image manager (actor 3) held
#guard rawEvent == utf8 "{\"escrow_id\":\"fred\",\"condition_code\":\"42\"}"
#guard parse rawEvent == some ("fred",42)
#guard parse (bytes "書類,𐅃\",:test" (-5)) == some ("書類,𐅃\",:test",-5)
#guard parse (bytes "fred" (2^511)) == none
#guard parse (bytes "fred" (-(2^511))) == some ("fred",-(2^511))
#guard (pay 4 rawEvent).isSome
#guard (pay 5 rawEvent).isNone && (pay 4 (bytes "other" 42)).isNone
#guard (pay 4 (bytes "fred" 7)).isNone
#guard [[255],rawEvent ++ [0],utf8 "{}",
  utf8 "{\"escrow_id\":\"fred\",\"condition_code\":42}",
  utf8 "{\"escrow_id\":\"fred\",\"condition_code\":\"042\"}",
  utf8 "{\"escrow_id\":\"fred\",\"condition_code\":\"42\",\"escrow_id\":\"fred\"}",
  utf8 "{\"condition_code\":\"42\",\"escrow_id\":\"fred\"}"].all fun arg =>
    (parse arg).isNone && (pay 4 arg).isNone
""", ROOT / "formal")

    def test_ordered_publications_and_late_denial(self):
        check_bundle(self.subject + """
#guard capture.map (·.publications) == some [.table 31,.json rawEvent,.table 32,.json rawEvent,
  .table 33,.account 1,.account 2,.account 1,.account 2,.asset 10,.quantity 13,.scope 0]
#guard (capture.bind (·.proposal)) == some ([⟨10,.transfer 1 2 13⟩],some 13)
def fail := report image {ready with eventCode := none} []
#guard fail.map (·.publications) == some [.table 31,.json [],.table 32,.json [],.table 33,.table 10]
#guard fail.map (·.trace.final) == some (.aborted 10 14)
#guard (fail.bind (·.proposal)).isNone
def charge (ctx : Context 4) := CodeEscrowPrivacy.observe image cfg ctx held 4 .trigger rawEvent
def host := delivered 4 42
def no := {host with auth := fun _ _ => false}
#guard (charge host).2 && !(charge no).2
#guard (charge host).1.map (·.publications) == (charge no).1.map (·.publications)
#guard (charge host).1.bind (·.proposal) == (charge no).1.bind (·.proposal)
""", ROOT / "formal")

    def test_dynamic_queries_after_commit(self):
        check_bundle(self.subject + """
open CodeEscrowRead (query collect Plan)
def runQuery (s : Escrow.State 4) := query image cfg maker s 4
def paid := commit image cfg (delivered 4 42) held 4 .trigger
def back := commit image cfg (actor 3 16) held 4 .refund
def gone := commit image cfg (actor 0 13) held 4 .cancel
#guard runQuery start == some [0,0,0,0,0,0]
#guard runQuery held == some [1,13,15,42,1,0]
#guard runQuery paid == some [1,13,15,42,2,15]
#guard runQuery gone == some [1,13,15,42,3,13]
#guard runQuery back == some [1,13,15,42,4,16]
def q : Plan := .ask 4 fun row => if row[4]? == some 2 then .ask 6 (fun _ => .stop) else .stop
#guard collect image cfg maker held q == some [(4,[1,13,15,42,1,0])]
#guard collect image cfg taker paid q == some [(4,[1,13,15,42,2,15]),(6,[0,0,0,0,0,0])]
#guard CodeEscrowRead.config image {ready with method := .config} == some 1
#guard CodeEscrowRead.numbers image {ready with method := .main} == some [1]
""", ROOT / "formal")

    def test_redaction_is_method_specific(self):
        check_bundle(self.subject + """
def original := {ready with row := some ⟨⟨0,10,13,15,.escrow 2 42⟩,12,none⟩}
def different := {ready with row := some ⟨⟨3,10,13,15,.escrow 2 42⟩,7,none⟩}
def hidden := {ready with row := some ⟨⟨0,10,13,15,.escrow 3 19⟩,5,none⟩}
def makeOffer (f : CodeEscrowSelect.Frame 4) := {f with method := CodeEscrowBlocks.Action.create}
def back (f : CodeEscrowSelect.Frame 4) := {f with method := CodeEscrowBlocks.Action.refund,slot := 16}
example {x} (ok : CodeEscrowImage.Checked x) :
    report x.file original rawEvent = report x.file different rawEvent ∧
    report x.file (makeOffer different) [] = report x.file (makeOffer hidden) [] ∧
    report x.file (back original) [] = report x.file (back hidden) [] := by
  simp only [CodeEscrowPrivacy.disclosure ok]
  exact ⟨rfl,rfl,rfl⟩
#guard (report image hidden rawEvent).map (·.trace.final) == some (.aborted 10 8)
""", ROOT / "formal")

    def test_decoded_text_binary_keys_and_incomplete_coverage(self):
        check_bundle(self.subject + r"""
def output (c : Credentials) (ts : List String) (extra : Chunks) :=
  release image ready rawEvent showRow [] extra codecs c sentEvents [] ts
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
def idle (c : Credentials) := release image ready rawEvent showRow [] []
  codecs c (p := people) [] [0] []
#guard (idle (creds [])).isSome && (idle ⟨none,none,[]⟩).isNone
#guard (release image ready rawEvent showRow [] [] codecs (creds [])
  (.exposeKey 0 :: sentEvents) [] []).isNone
""", ROOT / "formal")

    def test_combined_output(self):
        check_bundle(self.subject + """
def publish (c : Credentials) (ts : List String) (post : Chunks := frame ["tail"]) :=
  release image ready rawEvent showRow (frame ["head"]) post
    codecs c sentEvents [] ts
#guard publish (creds []) [] == some (frame ["head","escrow","1","12","end","tail"])
#guard (publish ⟨none,none,[]⟩ []).isNone
#guard (publish (creds []) ["not-covered"]).isNone
#guard ["headescrow","escrow112","endtail"].all (fun t => (publish (creds [t]) [t]).isNone)
#guard (publish (creds []) [] [(true,(utf8 key).take 19),(true,(utf8 key).drop 19)]).isNone
""", ROOT / "formal")


if __name__ == "__main__":
    unittest.main()
