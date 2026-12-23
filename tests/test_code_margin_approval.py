# SPDX-License-Identifier: Apache-2.0
"""Replay the three signed collateral routes against their compiled preflights."""
from pathlib import Path
import unittest

from lean_test_support import build_lean_modules
from test_code_margin_signed import MODEL as SIGNED
from test_code_margin_image import ARTIFACT, _margin, _retained, _table, _words
from check_asset_access import check_bundle

ROOT = Path(__file__).resolve().parents[1]
MODEL = "import SoraSwap.CodeMarginApproval\n" + SIGNED + """
open MarginPostedExamples (unit start funded taken paid fund take pay denied)
open CodeMarginSelect (input)
open CodeMarginCommit (Presence execute proposal)
open CodeMarginRuntime (preview)
open CodeMarginApproval (attempt)
set_option maxHeartbeats 20000000

def values (s : MarginPosted.State 3 3) :=
  (([0,1,2] : List (Fin 3)).map (s.ledger.balance 10),([0,1,2] : List (Fin 3)).map fun j =>
    (s.account j).map fun r => (r.owner.val,r.collateral,r.exposure,r.approval,r.healthBps,r.liquidations))
def operation (op : Ledger.Op 3) :=
  match op.action with
  | .transfer a b q => (op.asset,a.val,b.val,q)
  | _ => (0,0,0,0)
def matchesRoute (file : CodeImage.File) (flags : Presence) (before after : MarginPosted.State 3 3)
    (item : PostedExamples.Item) (route : MarginPosted.Route) (key : Fin 3)
    (i : MarginExecution.Call) (returned : Option Nat) :=
  let t := item.approval.ticket
  let decoded := decode users manager resolve t.key t.request.body
  let browser := readPrep "alice" t.method t.args
  let b := attempt manager item.approval (PostedExamples.call item) 0 key i
  let f := input manager.config before b flags.configured flags.stored flags.explicit
  let expected := item.ops.map operation
  decoded == some (0,route,signed key i) && browser == decoded &&
    (preview file f).any fun q =>
      q.ops.map operation == expected && q.returned == returned &&
      (proposal file flags manager.config before b).any fun p =>
        p.ops.map operation == expected && p.returned == returned &&
        (execute file flags manager.config before b).any fun out => values out == values after

def plain : Presence := ⟨false,false,false⟩
def plus : Presence := ⟨true,true,true⟩
def depositCall := attempt manager MarginPostedExamples.deposit.approval fund 0 0 (.deposit (2*unit))
def withdrawal := attempt manager MarginPostedExamples.withdraw.approval take 0 0 (.withdraw unit)
def settlement := attempt manager MarginPostedExamples.liquidate.approval pay 0 1 .liquidate
"""
CHECKS = """
#guard [plain,plus].all fun flags =>
  matchesRoute file flags start funded MarginPostedExamples.deposit .deposit 0 (.deposit (2*unit)) none &&
  matchesRoute file flags funded taken MarginPostedExamples.withdraw .withdraw 0 (.withdraw unit) none &&
  matchesRoute file flags taken paid MarginPostedExamples.liquidate .liquidate 1 .liquidate (some unit)
#guard !(matchesRoute file plain taken paid MarginPostedExamples.liquidate .liquidate 1 .liquidate (some 0))
#guard !(matchesRoute file plain funded taken MarginPostedExamples.withdraw .withdraw 0 (.withdraw (2*unit)) none)
#guard (execute file plain manager.config start withdrawal).isNone
#guard (execute file plus manager.config paid settlement).isNone
#guard (execute file plain manager.config taken {settlement with found := false}).isNone
#guard (execute file plain manager.config funded {withdrawal with auth := denied.inv.auth}).isNone
#guard (execute file plain manager.config funded {withdrawal with actor := 2}).isNone
#guard (execute file plain manager.config funded {depositCall with matchesMarket := false}).isNone
def noRole := {manager with assetOps := fun _ => false}
def restricted := attempt noRole MarginPostedExamples.deposit.approval fund 0 0 (.deposit (2*unit))
#guard (proposal file plain manager.config start restricted).isNone
#guard (preview file (input manager.config start restricted false false false)).isSome
#guard [depositCall,withdrawal,settlement].all fun a =>
  a.granted .assetOps && !a.granted .admin && !a.granted .entry
"""


class MarginApprovalTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        build_lean_modules("SoraSwap.CodeMarginApproval", "SoraSwap.BrowserExample",
                           "SoraSwap.MarginPostedExamples")

    def test_compiled_signatures_and_rejections(self):
        check_bundle(MODEL + f"def file : CodeImage.File := {_margin(_table(), _words())}\n" + CHECKS,
                     ROOT / "formal")

    @unittest.skipUnless(ARTIFACT.is_file(), "no retained PortfolioMargin image")
    def test_retained_signatures_and_rejections(self):
        check_bundle(MODEL + f"def file : CodeImage.File := {_retained()}\n" + CHECKS, ROOT / "formal")

    def test_authority_and_origin_of_every_posted_row(self):
        check_bundle(MODEL + """
open MultiSigner (Step Row events journal)
variable {p : SignerTimeline.Population} {xs : List (Step p 3)}
  {d : PostedHistory.Policy 3} {s t : MarginPosted.State 3 3}
  {before after : List (Row 3)} {row : Row 3} {x : CodePolicy.Loaded}
example (ok : CodeMarginImage.Checked x) (flags : Presence)
    (directory : SharedSafety.Coherent (events xs))
    (accepted : SharedSafety.accept d.users s.ledger xs (WriterAudit.permits d) = true)
    (codec : ∀ key, p.fields key = BodyCodec.decode)
    (initial : MarginPosted.Ready manager s)
    (scanned : PostedHistory.scan (MarginPosted.step d manager) s
      (PostedHistory.posted s.ledger xs) = some t)
    (split : journal s.ledger xs = before ++ row :: after) :
    ∃ key req j actor method id op, ∃ f : CodeMarginSelect.Frame 3, ∃ q,
      row.tag = some (key,req) ∧ p.verification j = p.verification key ∧
      decode d.users manager d.resolve key req.val.body = some (actor,method,signed id op) ∧
      CodeMarginSigned.Origins d.users manager d.resolve xs key req actor method (signed id op) ∧
      CodeMarginHistory.role (.account op) = .assetOps ∧ preview x.file f = some q ∧ q.ops = [row.op] := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,receipt,_,⟨j,_,_,issue,_⟩,_,_,_,_,_,read,_,origin,
    _,_,reproduced,packet⟩ := CodeMarginApproval.atRow ok flags directory accepted codec initial scanned split
  obtain ⟨_,⟨role,_,_⟩,q,view,_,same,_⟩ := reproduced
  exact ⟨_,_,j,_,_,_,_,_,q,receipt.identified,issue.publicKey.symm,read,origin,role,view,same.trans packet⟩
""", ROOT / "formal")


if __name__ == "__main__":
    unittest.main()
