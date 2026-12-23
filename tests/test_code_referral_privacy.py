# SPDX-License-Identifier: Apache-2.0
"""Host publications, redacted book projections and adaptive decisions."""
from pathlib import Path
import unittest

from lean_test_support import build_lean_modules
from test_code_referral_batch import _model
from check_asset_access import check_bundle

ROOT = Path(__file__).resolve().parents[1]
IMPORTS = """
import SoraSwap.CodeReferralOutput
import SoraSwap.PermitFunding
"""
COMMON = """
open CodeReferralSelect (input)
open CodeReferralReceipt (report)
open CodeReferralAdaptive (Plan Policy Response bit)
open CodeReferralSession (Scope Same)
open CodeReferralFunds (Balances Compatible)
def pre := (run cfg start first).1
def payer (i : Fin 4) := i = 0 ∨ i = 1
def scope : Scope 3 := fun i => i = 0
def allow : Policy 4 3 := fun _ _ _ _ => true
def hidden : Registry 4 3 :=
  ⟨{pre.ledger with
      supply := fun a => if a = 10 then 1677 else 0
      balance := fun a i => if a = 10 ∧ i = 2 then 77 else pre.ledger.balance a i},
   fun i => if i = 1 then {pre.book i with owner := some 0} else pre.book i⟩
def ready := input digits cfg pre.book claim
def script : Plan 4 scope :=
  .read ready (.mirror 0) fun view =>
    if view.bind (·[4]?) == some 300 then
      .write claim (fun _ => rfl) fun reply =>
        if reply.2 then
          .write (fund 500) (by intro h; cases h) fun _ =>
            .read ready (.mirror 1) fun _ => .done
        else .done
    else .done
def transcript (s : Registry 4 3) (grant : Policy 4 3 := allow) :=
  CodeReferralAdaptive.collect file digits cfg grant s script
theorem shared : Same scope pre.book hidden.book := by
  intro i
  by_cases h : i = 1
  · subst i
    exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,fun h => by cases h⟩
  simp only [hidden,h,ite_false]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,fun _ => rfl⟩
theorem cash : Balances cfg.asset payer pre.ledger hidden.ledger :=
  ⟨Iff.rfl,fun i h => by rcases h with rfl|rfl <;> rfl⟩
theorem compatible : Compatible cfg payer scope allow allow := by
  intro _ _ _ _ _ _ _ _ _ _ _
  rfl
theorem uses : CodeReferralFunds.uses payer script := by
  intro data
  dsimp only
  split
  · exact ⟨trivial,fun r => by
      dsimp only
      split
      · exact ⟨Or.inl rfl,fun _ _ => trivial⟩
      · trivial⟩
  · trivial
"""


def _subject():
    return IMPORTS + _model() + COMMON


class ReferralPrivacyTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        build_lean_modules("SoraSwap.CodeReferralOutput", "SoraSwap.PermitFunding")

    def test_claim_owner_check_and_early_abort(self):
        check_bundle(_subject() + """
open CodeReferralDecode (writes)
def wrong := report file {ready with actor := 2}
#guard wrong.map (·.publications) == some [.account 2,.account 3,.table 2]
#guard wrong.map (·.trace.final) == some (.aborted 2 9)
#guard wrong.map (fun r => writes r.trace.log) == some []
#guard wrong.map (fun r => CodeReferralDecode.packets r.trace.log) == some []
#guard (report file ready).map (·.publications) == some [
  .account 3,.account 3,.account 1,.account 3,.account 1,.account 3,.asset 10,.quantity 300,.scope 0]
#guard (report file (input digits cfg pre.book collect)).map (·.publications) ==
  some [.account 2,.account 2,.table 2]
#guard (report file (input digits cfg start.book child)).map (·.publications) ==
  some [.member 0,.member 1,.table 2]
""", ROOT / "formal")

    def test_accrual_uses_link_presence_and_hides_counters(self):
        check_bundle(_subject() + """
def next := input digits cfg pre.book (fund 500)
def changed := {next with book := fun _ => ⟨some 1,some 2,700,800,100,4⟩}
example {x} (ok : CodeReferralImage.Checked x) : report x.file next = report x.file changed := by
  rw [CodeReferralPrivacy.disclosure ok,CodeReferralPrivacy.disclosure ok]
  rfl
#guard (report file next).map (·.publications) == some [
  .asset 10,.account 0,.account 1,.account 0,.account 1,.asset 10,.quantity 500,.scope 0,.integer 6500]
#guard (report file {next with found := false}).map (·.publications) == some [.asset 10,.table 2]
#guard (report file {next with qty := 301}).map (·.trace.final) == some (.aborted 2 13)
""", ROOT / "formal")

    def test_observations_with_different_owners_and_recipient_funds(self):
        check_bundle(_subject() + """
example {x} (ok : CodeReferralImage.Checked x) :
    CodeReferralAdaptive.collect x.file digits cfg allow pre script =
      CodeReferralAdaptive.collect x.file digits cfg allow hidden script :=
  CodeReferralFunds.equal ok shared (Or.inr rfl) cash compatible script uses
def answers (s : Registry 4 3) := (transcript s).filterMap fun r =>
  match r with
  | .view data => data
  | _ => none
#guard answers pre == answers hidden
#guard (answers pre).map (·[4]?) == [some 300,some 400]
#guard (transcript pre).filterMap bit == [true,true]
#guard (transcript hidden).filterMap bit == [true,true]
#guard (pre.book 1).owner != (hidden.book 1).owner
#guard pre.ledger.balance 10 2 != hidden.ledger.balance 10 2
""", ROOT / "formal")

    def test_authorization_changes_observable_branch(self):
        check_bundle(_subject() + """
def deny : Policy 4 3 := fun _ _ _ _ => false
#guard (transcript hidden deny).filterMap bit == [false]
#guard (transcript pre).length == 4 && (transcript hidden deny).length == 2
def deniedCall := CodeReferralPrivacy.observe file digits cfg pre {claim with auth := fun _ _ => false}
def ignored := CodeReferralPrivacy.observe file digits cfg pre {claim with assetOps := false}
#guard !deniedCall.2 && (deniedCall.1.bind (·.proposal)).isSome
#guard !ignored.2 && ignored.1.isNone
""", ROOT / "formal")


if __name__ == "__main__":
    unittest.main()
