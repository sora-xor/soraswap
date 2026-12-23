# SPDX-License-Identifier: Apache-2.0
"""Run the submitted funding request through the role gate, scan and journal proof."""
from pathlib import Path
import unittest

from lean_test_support import build_lean_modules
from test_code_cover_image import _cover, _table, _words
from test_code_cover_origins import MODEL, POSTED
from check_asset_access import check_bundle

ROOT = Path(__file__).resolve().parents[1]
FIXTURE = """
open CodeCoverLive (empty)
open CodeCoverRelease
def host : CodeCoverInputs.Definition := ⟨true,some 0⟩
theorem accurate : CodeCoverInputs.Accurate host manager.config := ⟨rfl,by decide,rfl⟩
def permit : CodeCoverGate.Permit 2 := fun a m role =>
  a == 0 && m == .fund && role == .assetOps
def expected := CodeCoverCommit.record (initial start) empty (.fund unit) row.op
  {initial start with ledger := output}
def deliver (file : CodeImage.File) (entries : List AssetAccess.Entry)
    (grant : CodeCoverGate.Permit 2) (auth : Ledger.Admit 2) :=
  dispatch file entries grant host policy manager (initial start) empty auth 0 accepted
"""


class CoverReleaseTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        build_lean_modules("SoraSwap.CodeCoverRelease", "SoraSwap.SharedBudgetExamples")
        cls.source = ("import SoraSwap.CodeCoverRelease\n" + MODEL + POSTED + FIXTURE
                      + "def file : CodeImage.File := " + _cover(_table(), _words()) + "\n")

    def test_full_dispatch(self):
        check_bundle(self.source + """
def allow := (request entry).inv.auth
#guard (deliver file [entry] permit allow).any fun out =>
  out.value == .unit && out.payment == row.op &&
  out.after.ledger.balance 7 0 == output.balance 7 0 &&
  out.after.ledger.balance 7 1 == output.balance 7 1
#guard (deliver file [] permit allow).isNone
#guard (deliver file [entry,entry] permit allow).isNone
#guard (deliver file [{entry with role := .admin}] permit allow).isNone
#guard (deliver file [entry] (fun _ _ _ => false) allow).isNone
#guard (deliver file [entry] permit (fun _ _ => false)).isNone
#guard (CodeCoverGate.invoke file [entry] permit host manager allow (initial start)
  empty 0 3 .fund (.withdraw 0 unit)).isNone
""", ROOT / "formal")

    def test_exact_batch(self):
        check_bundle(self.source + """
def batch := PostedHistory.batch (request entry)
def scan (xs : List (PostedHistory.Batch 2)) :=
  scanImage file host policy manager (initial start) empty xs
#guard (scan [batch]).any fun (v,b) => v.ledger.balance 7 1 == output.balance 7 1 && b.count == 0
#guard (scan [{batch with ops := []}]).isNone
#guard (scan [{batch with ops := [row.op,row.op]}]).isNone
#guard (scan [{batch with name := "cover.policy_manager.withdraw_surplus"}]).isNone
#guard (scan [{batch with tag := none}]).isNone
""", ROOT / "formal")

    def test_accepted_row(self):
        check_bundle(self.source + """
example {files entries} (bundle : CodeCoverImage.Bundle files entries) {x : CodePolicy.Loaded}
    (h : CodeCoverImage.Checked x) :
    ∃ last, scanImage x.file host policy manager (initial start) empty
      (PostedHistory.posted start (history entry)) =
        some ({initial start with ledger := output},last) ∧
    ∃ a req before v b j msg actor r i,
      Source (p := people) policy manager a req actor r i j msg ∧
      dispatch x.file entries permit host policy manager before b (request entry).inv.auth
        a.ticket.key req = some (CodeCoverCommit.record before b i row.op v) := by
  obtain ⟨d,ok,_⟩ := CodeCoverLive.initialized start
  have table : CodeCoverHistory.Coherent (initial start,empty) := ⟨d,ok⟩
  obtain ⟨last,ran,_⟩ := (CodeCoverHistory.matchesScan h accurate table).mp posted
  refine ⟨last,ran,?_⟩
  obtain ⟨l,call,tail,t,a,req,s,v,r,actor,i,j,msg,b,receipt,secure,app,prior,post,later,paid,
    part,decoded,sent,early,source,all,_⟩ := CodeCoverRelease.atRow h accurate bundle directory
      checked (fun _ => rfl) (CoverExecution.initialized config backed) table ran single
  have route : r = .fund := by
    have root := congrArg AssetAccess.Entry.name receipt.entry
    have eq : r.name = "cover.policy_manager.fund_reserve" := app.entry.symm.trans root.symm
    cases r <;> first | rfl | contradiction
  have historyEq : history entry = l ++ .invoke call :: tail := receipt.history
  have same : call = request entry := by
    have inside : MultiSigner.Step.invoke call ∈ history entry := by rw [historyEq]; simp
    simpa [PermitFunding.history] using inside
  subst call
  subst r
  have kind := app.fields
  cases i <;> try contradiction
  rename_i q
  have movement : (⟨7,.transfer (0 : Fin 2) 1 unit⟩ : Ledger.Op 2) =
      ⟨7,.transfer actor 1 q⟩ := paid.2.2.1
  cases movement
  exact ⟨a,req,s,v,b,j,msg,0,.fund,.fund unit,source,sent permit⟩
""", ROOT / "formal")


if __name__ == "__main__":
    unittest.main()
