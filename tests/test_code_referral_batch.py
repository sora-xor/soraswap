# SPDX-License-Identifier: Apache-2.0
"""Compiled referral calls, ledger admission and exact mixed histories."""
from pathlib import Path
import unittest

from lean_test_support import build_lean_modules
from test_code_referral_history import MODEL as HISTORY
from test_code_referral_image import _referral, _table, _words
from check_asset_access import check_bundle

ROOT = Path(__file__).resolve().parents[1]
MODEL = "import SoraSwap.CodeReferralBatch\n" + HISTORY + """
set_option maxHeartbeats 20000000
open CodeReferralCommit (proposal commit)
def digits := some 26
"""


def _model():
    return MODEL + f"def file : CodeImage.File := {_referral(_table(), _words())}\n"


class ReferralBatchTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        build_lean_modules("SoraSwap.CodeReferralBatch")

    def test_compiled_run_matches_every_decision_transfer_and_final_balance(self):
        check_bundle(_model() + """
def result := CodeReferralBatch.run file digits cfg start attempts
#guard result.2.1 == bits
#guard result.2.2 == packets cfg lines
#guard result.2.2.length == 7
#guard ([0,1,2] : List (Fin 3)).all fun i => result.1.book i == finish.book i
#guard ([0,1,2,3] : List (Fin 4)).map (result.1.ledger.balance 10) == [100,100,800,600]
#guard result.1.ledger.supply 10 == 1600
#guard result.1.ledger.supply 11 == 0
""", ROOT / "formal")

    def test_failed_ledger_admission_rolls_back_tentative_accrual_and_claim(self):
        check_bundle(_model() + """
def ready := (run cfg start [parent,child]).1
def denied := {fund 500 with auth := fun _ _ => false}
def paid := commit file digits cfg ready (fund 500)
def withheld := {claim with auth := fun _ _ => false}
#guard (proposal file digits cfg ready denied).any fun q =>
  (q.book 0).pending == 300 && (q.book 1).pending == 200 &&
  q.op == some ⟨10,.transfer 0 1 500⟩
#guard (proposal file digits cfg paid withheld).any fun q =>
  (q.book 0).pending == 0 && (q.book 0).paid == 300 && (q.book 0).count == 1 &&
  q.op == some ⟨10,.transfer 1 3 300⟩
#guard (proposal file digits cfg ready {denied with assetOps := false,entry := true}).isNone
#guard (proposal file digits cfg paid {withheld with assetOps := false,entry := true}).isNone
#guard (proposal file digits cfg ready (fund 1600)).isSome
#guard (CodeReferralCommit.execute file digits cfg ready (fund 1600)).isNone
#guard (commit file digits cfg ready denied).book 0 == ready.book 0
#guard (commit file digits cfg ready denied).book 1 == ready.book 1
#guard (commit file digits cfg paid withheld).book 0 == paid.book 0
#guard (commit file digits cfg paid withheld).ledger.balance 10 1 == 600
#guard (CodeReferralBatch.run file digits cfg ready [denied,fund 1600,fund 500,withheld]).2 ==
    ([false,false,true,false],[⟨10,.transfer 0 1 500⟩])
""", ROOT / "formal")

    def test_share_endpoints_fallback_scale_and_treasury_owned_member(self):
        check_bundle(_model() + """
def simulate (share : Nat) (d : Option Nat) (amount : Nat) :=
  let setup := {cfg with direct := share,parent := 10000 - share,tick := CodeReferralSelect.unit d}
  let result := CodeReferralBatch.run file d setup start [parent,child,fund amount]
  (result.2.1,(result.1.book 0).pending,(result.1.book 1).pending)
#guard simulate 0 digits 500 == ([true,true,true],0,500)
#guard simulate 10000 digits 500 == ([true,true,true],500,0)
#guard simulate 6500 digits 501 == ([true,true,false],0,0)
#guard simulate 6500 none 501 == ([true,true,true],325,176)
#guard simulate 6500 (some 28) 501 == simulate 6500 none 501
#guard simulate 6500 digits 100 == ([true,true,true],0,100)
def shared := CodeReferralBatch.run file digits cfg start
  [bind 1 0 none,fund 500,pay 1 0 .claim,pay 1 0 (.accrue 100 true),pay 0 0 .claim]
#guard shared.2 == ([true,true,false,false,false],[⟨10,.transfer 0 1 500⟩])
#guard shared.1.book 0 == ⟨some 1,none,500,500,0,0⟩
#guard shared.1.ledger.balance 10 1 == 600
""", ROOT / "formal")

    def test_any_compiled_history_replays_exactly_without_failed_calls(self):
        check_bundle(MODEL + """
example {x : CodePolicy.Loaded} (ok : CodeReferralImage.Checked x)
    (xs : List (Attempt 4 3)) :
    let out := CodeReferralBatch.run x.file digits cfg start xs
    let validCalls := accepted xs out.2.1
    out.2.2 = packets cfg (journal cfg start xs) ∧
    CodeReferralBatch.run x.file digits cfg start validCalls =
      (out.1,List.replicate validCalls.length true,out.2.2) ∧
    out.1.ledger.balance 10 1 = 100 + ReferralExecution.due out.1.book := by
  refine ⟨?_,CodeReferralBatch.rejectedOmitted ok rfl config safe xs,
    (CodeReferralBatch.accounting ok rfl config safe xs).2.2.2.1⟩
  rw [CodeReferralBatch.exactRun ok rfl config safe]
""", ROOT / "formal")


if __name__ == "__main__":
    unittest.main()
