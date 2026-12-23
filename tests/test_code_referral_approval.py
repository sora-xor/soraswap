# SPDX-License-Identifier: Apache-2.0
"""Reproduce approved referral payments and protect the receipt from end to end."""
from pathlib import Path
import unittest

from lean_test_support import build_lean_modules
from test_code_referral_image import _referral, _table, _words
from check_asset_access import check_bundle

ROOT = Path(__file__).resolve().parents[1]
MODEL = """
import SoraSwap.CodeReferralRelease
import SoraSwap.CodeReferralJournal
import SoraSwap.ReferralPostedExamples
import SoraSwap.PermitFunding
open SoraSwap
open ReferralPostedExamples (start funded paid fund pay manager cfg unit policy)
open CodeReferralSelect (input)
open CodeReferralApproval (attempt)
open CodeReferralRelease (release Chunks)
open CodeReferralReceipt (report)
set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 20000000

def deposit := attempt (m := 2) fund 0 0 (.accrue (5 * unit) true)
def payout := attempt (m := 2) pay 0 0 .claim
def first := input (some 0) cfg start.book deposit
def last := input (some 0) cfg funded.book payout
"""


def _model():
    return MODEL + f"def file : CodeImage.File := {_referral(_table(), _words())}\n"


class ReferralApprovalTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        build_lean_modules("SoraSwap.CodeReferralRelease", "SoraSwap.CodeReferralJournal",
                           "SoraSwap.ReferralPostedExamples",
                           "SoraSwap.PermitFunding")

    def test_compiled_proposals_equal_the_approved_funding_and_claim(self):
        check_bundle(_model() + """
open CodeReferralCommit (execute)
#guard (report file first).any fun r => r.proposal == some fund.inv.ops
#guard (report file last).any fun r => r.proposal == some pay.inv.ops
#guard (execute file (some 0) cfg start deposit).any fun s =>
  s.book 0 == funded.book 0 && s.book 1 == funded.book 1 &&
  s.ledger.balance 10 1 == 6 * unit
#guard (execute file (some 0) cfg funded payout).any fun s =>
  s.book 0 == paid.book 0 && s.book 1 == paid.book 1 &&
  s.ledger.balance 10 1 == 3 * unit && s.ledger.balance 10 0 == 3 * unit
#guard (execute file (some 0) cfg paid payout).isNone
#guard (execute file (some 0) cfg funded {payout with actor := 2}).isNone
#guard (execute file (some 0) cfg funded {payout with member := 1}).isNone
#guard (execute file (some 0) cfg funded {payout with auth := fun _ _ => false}).isNone
example (p : SignerTimeline.Population) :
    PostedHistory.scan (ReferralPosted.step policy manager) start
      (PostedHistory.posted start.ledger (ReferralPostedExamples.history p ++ [.invoke pay])) = none :=
  (ReferralPostedExamples.duplicate p).2
""", ROOT / "formal")

    def test_whole_scan_replays_the_funding_then_claim_on_one_book(self):
        check_bundle(MODEL + """
open MultiSigner (Step Row journal)
open CodeReferralHistory (packets)
open CodeReferralJournal (Tracks)
open ReferralPostedExamples (history ready replay)
def expected : List (Ledger.Op 3) :=
  [⟨10,.transfer 0 1 (5*unit)⟩,⟨10,.transfer 1 0 (3*unit)⟩]
example (p : SignerTimeline.Population) {x : CodePolicy.Loaded}
    (ok : CodeReferralImage.Checked x) :
    ∃ calls, Tracks policy manager x.file (some 0) start (journal start.ledger (history p)) calls paid ∧
      calls.length = 2 ∧
      CodeReferralBatch.run x.file (some 0) cfg start calls = (paid,[true,true],expected) ∧
      packets cfg (CodeReferralHistory.journal cfg start calls) = expected := by
  obtain ⟨calls,tracked,compiled,ops⟩ :=
    CodeReferralJournal.full (digits := some 0) ok rfl ready (replay p).1
  have count : (journal start.ledger (history p)).length = 2 := rfl
  have lines : (journal start.ledger (history p)).map Row.op = expected := rfl
  rw [count,lines] at compiled
  rw [lines] at ops
  exact ⟨calls,tracked,(CodeReferralJournal.replay tracked).1.symm.trans count,compiled,ops⟩
""", ROOT / "formal")

    def test_journal_row_and_first_matching_browser_key_protect_the_same_transfer(self):
        check_bundle(MODEL + """
open MultiSigner (Step Row events journal)
open CodeReferralSigned (decode signed)
open CodeRoutePublication (Safe)
variable {p : SignerTimeline.Population} {xs : List (Step p 3)}
  {d : PostedHistory.Policy 3} {s t : ReferralExecution.Registry 3 2}
  {before after : List (Row 3)} {row : Row 3} {x : CodePolicy.Loaded}
example (ok : CodeReferralImage.Checked x)
    (directory : SharedSafety.Coherent (events xs))
    (accepted : SharedSafety.accept d.users s.ledger xs (WriterAudit.permits d) = true)
    (codec : ∀ key, p.fields key = BodyCodec.decode)
    (initial : ReferralPosted.Ready manager s)
    (scanned : PostedHistory.scan (ReferralPosted.step d manager) s
      (PostedHistory.posted s.ledger xs) = some t)
    (split : journal s.ledger xs = before ++ row :: after) :
    ∃ key req j actor method id op, ∃ f : CodeReferralSelect.Frame 3 2, ∃ q,
      row.tag = some (key,req) ∧ p.verification j = p.verification key ∧
      decode d.users manager d.resolve key req.val.body = some (actor,method,signed id op) ∧
      CodeReferralExecution.preview x.file f = some q ∧ q.op.toList = [row.op] ∧
      ∀ render prior later codecs creds idle texts chunks,
        release x.file f render prior later codecs creds (events xs) idle texts = some chunks →
        (∃ record, report x.file f = some record ∧ record.proposal = some [row.op] ∧
          chunks = prior ++ render record ++ later) ∧
        Safe p key codecs texts (chunks.map Prod.snd).flatten ∧
        Safe p j codecs texts (chunks.map Prod.snd).flatten := by
  obtain ⟨l,call,tail,_,_,_,approval,req,pre,post,method,actor,id,op,receipt,_,
    ⟨j,delivery,early,issue,_⟩,app,entry,_,_,_,read,_,_,_,_,reproduced,packet⟩ :=
    CodeReferralApproval.atRow (digits := some 0) ok (by rfl) directory accepted codec initial scanned split
  obtain ⟨_,q,preview,_,_,same,_⟩ := reproduced
  refine ⟨_,_,j,actor,method,id,op,_,q,receipt.identified,?_,read,preview,same.trans packet,?_⟩
  · exact issue.publicKey.symm
  intro render prior later codecs creds idle texts chunks published
  obtain ⟨⟨record,_,found,_,_,_,expected,eq⟩,keySafe,browserSafe,_⟩ :=
    CodeReferralRelease.protected_row (digits := some 0) ok rfl entry.2.1 receipt early issue app
      rfl published
  exact ⟨⟨record,found,expected,eq⟩,keySafe,browserSafe⟩
""", ROOT / "formal")

    def test_rendering_requires_key_and_sensitive_field_coverage_across_chunks(self):
        check_bundle(_model() + """
open PermitFunding (people)
open ClientEcho (utf8)
def key := SigningKeys.encode .secret true (people.secret 0)
def sent := [SignerTimeline.Event.send (p := people) 0 (.browser BrowserExample.delivery)]
def publish (tokens : List String) (names : List String) (head mid tail : String) :=
  release file last (fun _ => [(true,utf8 mid)]) [(true,utf8 head)] [(true,utf8 tail)]
    ⟨id,id,id⟩ ⟨none,none,tokens⟩ sent [] names
#guard (publish [key,"private"] ["private"] "left" "middle" "right").isSome
#guard (publish ["private"] ["private"] "left" "middle" "right").isNone
#guard (publish [key] ["private"] "left" "middle" "right").isNone
#guard (publish [key,"private"] ["private"] "pr" "iva" "te").isNone
#guard (publish [key] [] "" key "").isNone
""", ROOT / "formal")


if __name__ == "__main__":
    unittest.main()
