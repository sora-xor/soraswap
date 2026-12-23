# SPDX-License-Identifier: Apache-2.0
"""Reproduce all four signed operator routes from their own stored states."""
from pathlib import Path
import unittest

from lean_test_support import build_lean_modules
from test_code_operator_signed import MODEL as SIGNED
from test_code_operator_image import ARTIFACT, _operator, _retained, _table, _words
from check_asset_access import check_bundle

ROOT = Path(__file__).resolve().parents[1]
MODEL = """
import SoraSwap.CodeOperatorJournal
import SoraSwap.CodeOperatorRelease
""" + SIGNED + """
open OperatorPostedExamples (unit start accrued bonded claimed paid fee deposit collect pay
  policy history replay)
open CodeOperatorSelect (Registry input)
open CodeOperatorCommit (execute proposal)
open CodeOperatorRuntime (preview)
open CodeOperatorApproval (attempt)
open CodeOperatorHistory (payments)
open CodeOperatorRelease (release)
open CodeOperatorReceipt (report)
set_option maxHeartbeats 20000000

def terms (s : OperatorExecution.State 3 2) :=
  (([0,1,2] : List (Fin 3)).map (s.ledger.balance 10),([0,1] : List (Fin 2)).map fun i =>
    (s.book i).map fun r => (r.funds.bonded,r.funds.pending,r.funds.fees,r.funds.jailed))
def operation (op : Ledger.Op 3) :=
  match op.action with
  | .transfer a b q => (op.asset,a.val,b.val,q)
  | _ => (0,0,0,0)
def matchesRoute (file : CodeImage.File) (assets : Registry) (before after : OperatorPosted.State 3 2)
    (item : PostedExamples.Item) (route : OperatorPosted.Route)
    (task : OperatorExecution.Task) (returned : Option Nat) :=
  let t := item.approval.ticket
  let body := decode users manager resolve t.key t.request.body
  let browser := readPrep "alice" t.method t.args
  let call := PostedExamples.call item
  let b := attempt manager item.approval call 0 0 task
  let f := input assets b.ctx before.book b.call
  let expected := item.ops.map operation
  body == some (0,route,signed 0 task) && browser == body &&
    (preview file f).any fun q =>
      (payments q.flow).map operation == expected && q.amount == returned &&
      (proposal file assets b.ctx before.book b.call).any fun p =>
        (payments p.flow).map operation == expected && p.amount == returned &&
        (execute file assets b.ctx before.book b.call).any fun out =>
          (payments out.receipt.flow).map operation == expected && terms out.state == terms after.book
"""
CHECKS = """
def absent : Registry := fun _ => none
#guard [absent,(fun _ => some none),(fun _ => some (some 0)),(fun _ => some (some 28))].all fun defs =>
  matchesRoute file defs start accrued OperatorPostedExamples.accrue .accrue (.accrue unit) none &&
  matchesRoute file defs accrued bonded OperatorPostedExamples.bond .bond (.bond unit) none &&
  matchesRoute file defs bonded claimed OperatorPostedExamples.claim .claim .claim (some unit) &&
  matchesRoute file defs claimed paid OperatorPostedExamples.withdraw .withdraw .withdraw (some unit)
def payout := attempt manager OperatorPostedExamples.claim.approval collect 0 0 .claim
def redemption := attempt manager OperatorPostedExamples.withdraw.approval pay 0 0 .withdraw
#guard (execute file absent payout.ctx accrued.book payout.call).isNone
#guard (execute file absent payout.ctx claimed.book payout.call).isNone
#guard (execute file absent redemption.ctx paid.book redemption.call).isNone
#guard (execute file absent {redemption.ctx with now := 6} claimed.book redemption.call).isNone
#guard (execute file absent {payout.ctx with actor := 2} bonded.book payout.call).isNone
#guard (execute file absent payout.ctx bonded.book (.act 1 .claim)).isNone
#guard (execute file absent {payout.ctx with auth := fun _ _ => false} bonded.book payout.call).isNone
#guard !(matchesRoute file absent bonded claimed OperatorPostedExamples.claim .claim .claim (some (unit+1)))
#guard !(matchesRoute file absent accrued bonded OperatorPostedExamples.bond .bond (.bond (2*unit)) none)
"""


class OperatorApprovalTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        build_lean_modules("SoraSwap.CodeOperatorJournal", "SoraSwap.CodeOperatorRelease",
                           "SoraSwap.BrowserExample", "SoraSwap.OperatorPostedExamples")

    def test_compiled_routes_decode_prepare_and_post(self):
        check_bundle(MODEL + f"def file : CodeImage.File := {_operator(_table(), _words())}\n" + CHECKS,
                     ROOT / "formal")

    @unittest.skipUnless(ARTIFACT.is_file(), "no retained OperatorRegistry image")
    def test_retained_routes_decode_prepare_and_post(self):
        check_bundle(MODEL + f"def file : CodeImage.File := {_retained()}\n" + CHECKS, ROOT / "formal")

    def test_four_approvals_with_one_denied_payment_and_arbitrary_asset_metadata(self):
        check_bundle(MODEL + """
open MultiSigner (Row journal)
def expected := fee.inv.ops ++ deposit.inv.ops ++ collect.inv.ops ++ pay.inv.ops
example {x} (ok : CodeOperatorImage.Checked x) (p : SignerTimeline.Population) (assets : Registry) :
    ∃ calls, CodeOperatorJournal.Tracks policy manager x.file assets start
      (journal start.ledger (history p)) calls paid ∧ calls.length = 4 ∧
      CodeOperatorBatch.run x.file assets start.book calls = (paid.book,List.replicate 4 true,expected) ∧
      CodeOperatorHistory.packets (CodeOperatorHistory.journal manager.tick start.book calls) = expected := by
  obtain ⟨calls,tracked,compiled,ops⟩ := CodeOperatorJournal.full ok assets (replay p).1
  have count : (journal start.ledger (history p)).length = 4 := rfl
  have lines : (journal start.ledger (history p)).map Row.op = expected := rfl
  rw [count,lines] at compiled
  rw [lines] at ops
  exact ⟨calls,tracked,(CodeOperatorJournal.replay tracked).1.symm.trans count,compiled,ops⟩
""", ROOT / "formal")

    def test_row_binds_the_signing_account_preflight_transfer_and_rendered_stream(self):
        check_bundle(MODEL + """
open MultiSigner (Step Row events journal)
open CodeRoutePublication (Safe)
variable {p : SignerTimeline.Population} {xs : List (Step p 3)}
  {d : PostedHistory.Policy 3} {s t : OperatorPosted.State 3 2}
  {before after : List (Row 3)} {row : Row 3} {x : CodePolicy.Loaded}
example (ok : CodeOperatorImage.Checked x) (assets : Registry)
    (directory : SharedSafety.Coherent (events xs))
    (accepted : SharedSafety.accept d.users s.ledger xs (WriterAudit.permits d) = true)
    (codec : ∀ key, p.fields key = BodyCodec.decode)
    (initial : OperatorPosted.Ready manager s)
    (scanned : PostedHistory.scan (OperatorPosted.step d manager) s
      (PostedHistory.posted s.ledger xs) = some t)
    (split : journal s.ledger xs = before ++ row :: after) :
    ∃ key req j actor method id op, ∃ f : CodeOperatorSelect.Frame 3, ∃ q,
      row.tag = some (key,req) ∧ p.verification j = p.verification key ∧
      decode d.users manager d.resolve key req.val.body = some (actor,method,signed id op) ∧
      preview x.file f = some q ∧ payments q.flow = [row.op] ∧
      ∀ render prior later codecs creds idle texts chunks,
        release x.file f render prior later codecs creds (events xs) idle texts = some chunks →
        (∃ record flow amount, report x.file f = some record ∧ record.proposal = some (flow,amount) ∧
          payments flow = [row.op] ∧ chunks = prior ++ render record ++ later) ∧
        Safe p key codecs texts (chunks.map Prod.snd).flatten ∧
        Safe p j codecs texts (chunks.map Prod.snd).flatten := by
  obtain ⟨l,call,tail,_,_,_,approval,req,pre,post,method,actor,id,op,_,receipt,_,
    ⟨j,delivery,early,issue,_⟩,app,_,_,_,_,read,_,_,_,_,reproduced,packet⟩ :=
    CodeOperatorApproval.atRow ok assets directory accepted codec initial scanned split
  obtain ⟨_,_,q,view,_,same,_⟩ := reproduced
  refine ⟨_,_,j,actor,method,id,op,_,q,receipt.identified,?_,read,view,same.trans packet,?_⟩
  · exact issue.publicKey.symm
  intro render prior later codecs creds idle texts chunks published
  obtain ⟨⟨record,_,found,_,_,_,expected,flow,eq⟩,keySafe,browserSafe,_⟩ :=
    CodeOperatorRelease.protected_row (assets := assets) ok receipt early issue app rfl published
  exact ⟨⟨record,_,_,found,expected,flow,eq⟩,keySafe,browserSafe⟩
""", ROOT / "formal")


if __name__ == "__main__":
    unittest.main()
