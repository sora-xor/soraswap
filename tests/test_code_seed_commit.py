# SPDX-License-Identifier: Apache-2.0
"""Typed transfer, accounting and atomic failure checks."""
import unittest

from lean_test_support import build_lean_modules
from test_code_seed_image import HAS_CURRENT, ROOT
from test_code_seed_trace import current_model, model
from check_asset_access import check_bundle


class SeedCommitTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        build_lean_modules("SoraSwap.CodeSeedFailure", "SoraSwap.CodeSeedRelease",
                           "SoraSwap.CodeSeedDisclosure", "SoraSwap.SeedPostedExamples",
                           "SoraSwap.CodeC10SeedABI", "SoraSwap.CodeC10SeedLedger")

    def test_amounts_and_destinations(self):
        check_bundle(model() + """
open CodeSeedRules (move)
open CodeSeedRuntime (prepare)
#guard move image (1 : Fin 4) 2 10 0 == some []
#guard move image (1 : Fin 4) 1 10 unit == some []
#guard move image (1 : Fin 4) 2 10 unit == some [⟨10,.transfer 1 2 unit⟩]
#guard (prepare image manager start 1 7 11 12 13).any fun o =>
  o.staged == [⟨10,.transfer 1 2 11⟩,⟨20,.transfer 1 2 12⟩] &&
  [o.slot,o.totals.count,o.totals.base,o.totals.quote,o.totals.shares,o.shares] == [7,1,11,12,13,13]
#guard (prepare image manager funded 1 8 19 20 21).any fun o =>
  [o.slot,o.totals.count,o.totals.base,o.totals.quote,o.totals.shares,o.shares] ==
    [8,2,unit+19,2*unit+20,3*unit+21,21]
#guard (prepare image {manager with paused := true} start 1 7 11 12 13).isNone
#guard (prepare image manager start 0 7 11 12 13).isNone
#guard (prepare image manager start 1 7 11 12 0).isNone
""", ROOT / "formal")

    @unittest.skipUnless(HAS_CURRENT, "no retained C10 executor or pool")
    def test_direct_factory_and_top_up(self):
        check_bundle(current_model() + """
open CodeC10SeedLedger (step)
open PostedHistory (batch scan)
#guard (step image Direct.policy Direct.manager Direct.start (batch Direct.pay)).any fun v =>
  v.totals.shares == 3*unit && v.free 10 == 0 && v.free 20 == 0 &&
  v.ledger.balance 10 0 == 3*unit && v.ledger.balance 20 0 == 3*unit
#guard (step image Direct.policy Direct.manager Direct.paid (batch Direct.pay)).isNone
def replay (xs : List (MultiSigner.Call 4)) :=
  scan (step image policy manager) start (xs.map batch)
#guard (replay [fund,pay]).any fun v =>
  v.totals.count == 2 && v.totals.base == 2*unit && v.totals.quote == 4*unit &&
  v.totals.shares == 6*unit && v.slot == 3 && v.base.current.shares == 6*unit &&
  v.ledger.balance 20 1 == 9*unit && v.ledger.balance 10 0 == 4*unit &&
  v.ledger.balance 10 2 == 0 && v.ledger.balance 20 2 == 0 &&
  v.base.reserve == 2*unit && v.quote.reserve == 4*unit && (v.sales.sale 2).inventory == 2*unit
#guard (replay [fund,pay,pay]).isNone
#guard (replay [fund,fund]).isNone
""", ROOT / "formal")

    def test_ledger_refusal_at_every_position(self):
        self._refusals(model(), "CodeSeedRuntime")

    @unittest.skipUnless(HAS_CURRENT, "no retained C10 executor or pool")
    def test_c10_ledger_refusal_at_every_position(self):
        self._refusals(current_model(), "CodeC10SeedLedger")

    def _refusals(self, source, runtime):
        check_bundle(source + f"""
open {runtime} (execute)
open CodeSeedRuntime (atomic)
def prefixOps := pay.inv.ops.take 1
def suffixOps := pay.inv.ops.drop 5
def attempt (auth : Ledger.Admit 4) :=
  execute image manager funded 1 3 unit (2*unit) prefixOps suffixOps auth
#guard (attempt pay.inv.auth).any fun (o,l) =>
  o.totals.count == 2 && l.balance 10 0 == 4*unit && o.shares == 3*unit
#guard (attempt denied.inv.auth).isNone
#guard pay.inv.ops.length == 6 && pay.inv.ops.all fun blocked =>
  let result := attempt (fun _ op => op != blocked)
  let (l,t,h,answer) := atomic funded result
  result.isNone && answer.isNone && t.count == 1 && t.shares == 3*unit && h == funded.slot &&
  [10,20].all fun asset => ([0,1,2,3] : List (Fin 4)).all fun account =>
    l.balance asset account == funded.ledger.balance asset account
""", ROOT / "formal")

    def test_rejected_budgets_targets_and_journals(self):
        check_bundle(model() + """
open CodeSeedHistory (step)
def check (c : SeedPosted.Manager 4) := step image Direct.policy c Direct.start (PostedHistory.batch Direct.pay)
#guard (check {Direct.manager with cap := 1}).isNone
#guard (check {Direct.manager with allowedFactory := 1}).isNone
#guard (check {Direct.manager with positionBin := 1}).isNone
#guard (check {Direct.manager with paused := true}).isNone
#guard (check {Direct.manager with assetOps := fun _ => false}).isNone
def b := PostedHistory.batch fund
#guard [[],b.ops.reverse,b.ops.take 4,b.ops ++ b.ops].all fun ops =>
  (step image policy manager start {b with ops}).isNone
#guard (step image policy {manager with plans := fun _ => some (unit,unit)} start b).isNone
#guard (step image policy manager {start with slot := 4} b).isNone
""", ROOT / "formal")
