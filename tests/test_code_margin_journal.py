# SPDX-License-Identifier: Apache-2.0
"""Preserve identities and post-state across positive margin payment segments."""
from pathlib import Path
import unittest

from lean_test_support import build_lean_modules
from test_code_margin_approval import MODEL as APPROVAL
from test_code_margin_image import ARTIFACT, _margin, _retained, _table, _words
from check_asset_access import check_bundle

ROOT = Path(__file__).resolve().parents[1]
MODEL = "import SoraSwap.CodeMarginJournal\n" + APPROVAL + """
open MarginPostedExamples (policy history replay)
open CodeMarginBatch (Tags run)
open CodeMarginJournal (Tracks)
open MultiSigner (journal Row)

def ordered := [depositCall,withdrawal,settlement]
def tags : Tags 3 3 := fun s b => if (s.account b.id).isSome then plus else plain
def blocked := {withdrawal with auth := denied.inv.auth}
def observed (file : CodeImage.File) (flags : Tags 3 3) (xs : List (CodeMarginHistory.Attempt 3 3)) :=
  let (s,bits,ops) := run file flags manager.config start xs
  (values s,bits,ops.map operation)
def packets := [(10,0,1,2*unit),(10,1,0,unit),(10,1,2,unit)]
"""
CHECKS = """
#guard observed file tags ordered == (values paid,[true,true,true],packets)
#guard observed file (fun _ _ => plain) ordered == observed file (fun _ _ => plus) ordered
#guard observed file tags [depositCall,blocked,withdrawal,settlement,settlement] ==
  (values paid,[true,false,true,true,false],packets)
#guard observed file tags [withdrawal,depositCall,settlement] != observed file tags ordered
def noAsset := {settlement with found := false}
#guard observed file tags [depositCall,withdrawal,noAsset] ==
  (values taken,[true,true,false],packets.take 2)
#guard observed file tags [depositCall,withdrawal,withdrawal] ==
  (values (MarginPostedExamples.act taken 0 (.withdraw unit)),[true,true,true],
   [(10,0,1,2*unit),(10,1,0,unit),(10,1,0,unit)])
"""


class MarginJournalTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        build_lean_modules("SoraSwap.CodeMarginJournal", "SoraSwap.BrowserExample",
                           "SoraSwap.MarginPostedExamples")

    def test_payment_order_rejection_and_duplicates(self):
        check_bundle(MODEL + f"def file : CodeImage.File := {_margin(_table(), _words())}\n" + CHECKS,
                     ROOT / "formal")

    @unittest.skipUnless(ARTIFACT.is_file(), "no retained PortfolioMargin image")
    def test_retained_payment_replay(self):
        check_bundle(MODEL + f"def file : CodeImage.File := {_retained()}\n" + CHECKS, ROOT / "formal")

    def test_proved_segment_correspondence_and_authority(self):
        check_bundle(MODEL + """
variable {x : CodePolicy.Loaded} (p : SignerTimeline.Population)
example (ok : CodeMarginImage.Checked x) :
    ∃ calls, Tracks policy manager x.file start (journal start.ledger (history p)) calls paid ∧
      (∀ flags, run x.file flags manager.config start calls =
        (paid,[true,true,true],(journal start.ledger (history p)).map Row.op)) ∧
      ∀ b ∈ calls, CodeMarginHistory.role b.method = .assetOps ∧ b.granted .assetOps = true := by
  obtain ⟨calls,tracked,ran,_⟩ := CodeMarginJournal.full ok (replay p).1
  refine ⟨calls,tracked,ran,?_⟩
  intro b mem
  obtain ⟨role,grant,_⟩ := CodeMarginJournal.permissions tracked b mem
  exact ⟨role,grant⟩
example : ((journal start.ledger (history p)).map Row.op).map operation = packets := by rfl
example : PostedHistory.scan (MarginPosted.step policy manager) start
    (PostedHistory.posted start.ledger (history p ++ [.invoke pay])) = none :=
  (MarginPostedExamples.duplicate p).2
""", ROOT / "formal")


if __name__ == "__main__":
    unittest.main()
