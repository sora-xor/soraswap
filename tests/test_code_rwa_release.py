# SPDX-License-Identifier: Apache-2.0
"""Concrete disclosure, noninterference and whole-stream signer coverage."""
from pathlib import Path
import unittest

from lean_test_support import build_lean_modules
from test_code_rwa_commit import MODEL
from test_code_rwa_views import _complete_words, _manager
from check_asset_access import check_bundle

ROOT = Path(__file__).resolve().parents[1]
IMPORTS = """
import SoraSwap.CodeRwaOutput
import SoraSwap.PermitFunding
"""
COMMON = """
open CodeRwaReceipt (Receipt report observe)
open CodeRwaRelease (Chunks release)
open PermitFunding (people)
open ClientEcho (utf8 Credentials)
def key := SigningKeys.encode .secret true (people.secret 0)
def creds (extra : List String) : Credentials := ⟨none,none,key :: extra⟩
def sentEvents := [SignerTimeline.Event.send (p := people) 0 (.browser BrowserExample.delivery)]
def codecs : ResponseTokens.Codecs := ⟨id,id,id⟩
def frame (ss : List String) : Chunks := ss.map fun s => (true,utf8 s)
def showRow (r : Receipt 4) : Chunks :=
  frame ["rwa",toString ((r.proposal.map (·.1.length)).getD 0),toString r.publications.length,"end"]
def capture (a : Fin 4) := report manager z cfg book a 8 (.settle 2)
"""


class RwaReleaseTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        build_lean_modules("SoraSwap.CodeRwaOutput", "SoraSwap.PermitFunding")
        cls.subject = IMPORTS + MODEL + f"def manager : CodeImage.File := {_manager(_complete_words())}\n" + COMMON

    def test_settlement_and_denied_admission(self):
        check_bundle(self.subject + """
#guard (capture 2).map (·.publications) == some [.account 2,.account 2,.account 2,.account 0,
  .asset 20,.quantity 7,.scope 0,.account 1,.account 2,.asset 10,.quantity 5,.scope 0]
#guard (capture 3).map (·.publications) == some [.account 2,.account 3,.table 4]
#guard (capture 3).map (·.trace.final) == some (.aborted 4 2)
#guard (capture 3).bind (·.proposal) |>.isNone
#guard ((capture 2).bind (·.proposal)).map (fun p => (p.1.length,p.2)) == some (2,some 7)
#guard (observe manager z cfg grant book 2 8 (.settle 2)).2
#guard !(observe manager z cfg navOnly book 2 8 (.settle 2)).2
#guard (report manager z cfg book 2 7208 (.settle 2)).map (·.trace.final) == some (.aborted 4 15)
#guard (report manager z cfg book 0 9 (.cancel 1)).map (·.publications) == some [.table 4]
""", ROOT / "formal")

    def test_hidden_ledger_and_duplicate_ticket_contents(self):
        check_bundle(IMPORTS + MODEL + """
def changed : Redemption.State 4 5 := {book with
  ledger := till
  ticket := fun i => if i = 1 then some ⟨2,999,234,555,123,3⟩ else book.ticket i}
example {x} (ok : CodeRwaImage.Checked x) :
    CodeRwaReceipt.report x.file z cfg book 2 8 (.settle 2) =
    CodeRwaReceipt.report x.file z cfg changed 2 8 (.settle 2) := by
  have one : CodeRwaSelect.Accurate z cfg book := ⟨rfl,rfl⟩
  have two : CodeRwaSelect.Accurate z cfg changed := ⟨rfl,rfl⟩
  rw [CodeRwaPrivacy.disclosure ok one,CodeRwaPrivacy.disclosure ok two]
  rfl
def other : Redemption.State 4 5 := {changed with ticket := fun _ => some ⟨3,11,0,45,11,2⟩}
example : CodeRwaPrivacy.mask book 0 (.request 2 1 0) =
    CodeRwaPrivacy.mask other 0 (.request 2 1 0) := rfl
""", ROOT / "formal")

    def test_adaptive_queries_and_output_boundaries(self):
        check_bundle(self.subject + """
open CodeRwaOutput (Plan Transcript collect)
def queries : Plan 5 3 :=
  .ask (.state 2) fun row =>
    if row.head? = some 1 then .ask (.terms 2) fun _ => .done else .done
def windows : CodeRwaRead.Windows 3 := fun _ => none
def browse (d : D) := (collect manager d windows queries).map (·.map Prod.snd)
#guard browse market == some [[0,0,0,0]]
#guard browse quoted == some [[1,5,7,1],[price,7,7207]]
#guard browse paid == some [[1,5,7,2],[price,7,7207]]
def emitRows (ts : List String) (c : Credentials) :=
  CodeRwaOutput.release manager quoted windows queries
    (fun rows => frame (rows.map (fun r => toString r.2.length)))
    (frame ["before"]) (frame ["after"]) codecs c sentEvents [] ts
#guard emitRows [] (creds []) == some (frame ["before","4","3","after"])
#guard (emitRows [] ⟨none,none,[]⟩).isNone
#guard ["before4","43","3after"].all (fun t => (emitRows [t] (creds [t])).isNone)
""", ROOT / "formal")

    def test_decoded_text_binary_keys_and_incomplete_coverage(self):
        check_bundle(self.subject + r"""
def output (c : Credentials) (ts : List String) (extra : Chunks) :=
  release manager z cfg book 2 8 (.settle 2) showRow [] extra codecs c sentEvents [] ts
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
def idle (c : Credentials) := release manager z cfg book 2 8 (.settle 2) showRow [] []
  codecs c (p := people) [] [0] []
#guard (idle (creds [])).isSome && (idle ⟨none,none,[]⟩).isNone
#guard (release manager z cfg book 2 8 (.settle 2) showRow [] [] codecs (creds [])
  (.exposeKey 0 :: sentEvents) [] []).isNone
""", ROOT / "formal")

    def test_combined_output(self):
        check_bundle(self.subject + """
def publish (c : Credentials) (ts : List String) (post : Chunks := frame ["tail"]) :=
  release manager z cfg book 2 8 (.settle 2) showRow (frame ["head"]) post
    codecs c sentEvents [] ts
#guard publish (creds []) [] == some (frame ["head","rwa","2","12","end","tail"])
#guard (publish ⟨none,none,[]⟩ []).isNone
#guard (publish (creds []) ["not-covered"]).isNone
#guard ["headrwa","rwa212","endtail"].all (fun t => (publish (creds [t]) [t]).isNone)
#guard (publish (creds []) [] [(true,(utf8 key).take 19),(true,(utf8 key).drop 19)]).isNone
""", ROOT / "formal")


if __name__ == "__main__":
    unittest.main()
