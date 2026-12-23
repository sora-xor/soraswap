# SPDX-License-Identifier: Apache-2.0
"""Independent controls for the reviewed successful path lengths."""
from collections import Counter
from dataclasses import replace
from pathlib import Path
import sys
import unittest
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
import check_path_counts as pc
from check_asset_access import check_bundle
from lean_test_support import build_lean_modules
from asset_paths import Path as P, SKIP, paths


WRITE = P("write", "transfer")
TICK = "dlmm_hooks.hook_manager.native_twamm_tick"


def seq(*parts):
    return P("seq", children=parts)


def run(root, **helpers):
    return pc.counts({"root": root, **helpers}, {"root"})["root"]


class PathCounts(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.snapshot = pc.Snapshot.read(ROOT)
        cls.nodes = pc.graph(cls.snapshot)
        cls.table = paths(cls.snapshot, cls.nodes)
        cls.public = {name for name, node in cls.nodes.items() if node.kind != "private"}
        cls.results = pc.counts(cls.table, cls.public)

    def test_reviewed_inventory(self):
        pc.check(self.snapshot)
        self.assertEqual(self.results.keys(), self.public)
        self.assertEqual(len(self.results), 370)
        self.assertEqual(self.results[TICK], {0, *range(2, 257)})
        groups = Counter(tuple(pc.intervals(values)) for values in self.results.values())
        self.assertEqual(groups, {
            ((0, 0),): 283, ((0, 1),): 46, ((0, 2),): 9, ((0, 3),): 3,
            ((0, 4),): 2, ((0, 5),): 1, ((0, 6),): 1, ((0, 8),): 1,
            ((1, 1),): 15, ((1, 4),): 2, ((2, 2),): 2, ((2, 3),): 1,
            ((2, 4),): 3, ((0, 0), (2, 256)): 1,
        })
        self.assertEqual(self.results["launchpad.sale_factory.create_token_sale"], {2, 3})
        self.assertEqual(self.results["vaults.manager.deposit"], {2})
        self.assertEqual(self.results["dlmm.dlmm_router.route_swap"], {2, 3, 4})

    def test_two_fills_and_an_underpriced_quote(self):
        build_lean_modules("SoraSwap.PathPayments", "SoraSwap.TickReconciliationExamples")
        check_bundle("""
import SoraSwap.PathPayments
import SoraSwap.TickReconciliationExamples

open SoraSwap SoraSwap.TickReconciliationExamples
open SoraSwap.SwapIntentExamples (amount received)
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 512

example (i : Nat) :
    ops[i]? = (PathPayments.fills routes)[i/4]?.bind fun f =>
      (PathPayments.legs venue.host f)[i%4]? := by
  apply PathPayments.indexed
  rw [← exact_fills.2.1]
  exact exact_fills.2.2.2.2.2

example :
    PathPayments.fills (plan booked 1).entries =
      [⟨true,amount,received,received⟩,⟨true,unit,secondPaid,secondPaid⟩] ∧
    ops[3]? = some ⟨11,.transfer 0 2 received⟩ ∧
    ops[4]? = some ⟨10,.transfer 2 0 unit⟩ ∧
    ops[7]? = some ⟨11,.transfer 0 2 secondPaid⟩ ∧ ops[8]? = none ∧
    PathPayments.fills (plan closed 2).entries = [] := by
  decide +kernel

-- Counts and kinds alone leave reordering of two four-leg swaps invisible.
example :
    PathCounts.permits AmountRoute.root (AssetPath.kinds (small ++ large)) = true ∧
    TwammPosted.execute booked 0 1 (small ++ large) .tick = none :=
  ⟨by decide +kernel,reversed.1⟩
""", ROOT / "formal")

    def test_return_reject_and_call_boundaries(self):
        helper = seq(WRITE, P("return"), WRITE)
        self.assertEqual(run(helper), {1})
        self.assertEqual(run(seq(P("call", "f"), WRITE), f=helper), {2})
        self.assertEqual(run(seq(WRITE, P("reject"))), set())
        self.assertEqual(run(P("choice", children=(seq(WRITE, P("reject")), SKIP))), {0})
        self.assertEqual(run(P("choice", children=(seq(WRITE, WRITE), SKIP))), {0, 2})

    def test_fixed_and_bounded_rounds(self):
        pair = seq(WRITE, WRITE)
        self.assertEqual(run(P("loop", 0, (pair,))), {0})
        self.assertEqual(run(P("loop", 3, (pair,))), {6})
        self.assertEqual(run(P("upto", 3, (pair,))), {0, 2, 4, 6})
        self.assertEqual(run(P("upto", 3, (P("reject"),))), {0})
        self.assertEqual(pc.intervals({0, 1, 3, 5, 6, 7}), [(0, 1), (3, 3), (5, 7)])

    def test_only_nearest_loop_consumes_break(self):
        inner = P("loop", 4, (seq(WRITE, P("break"), WRITE),))
        outer = P("loop", 3, (seq(inner, WRITE),))
        self.assertEqual(run(seq(outer, WRITE)), {7})
        returned = P("loop", 4, (seq(WRITE, P("return")),))
        self.assertEqual(run(seq(P("loop", 3, (returned,)), WRITE)), {1})
        mixed = P("choice", children=(P("break"), seq(WRITE, P("return"))))
        self.assertEqual(run(seq(P("loop", 3, (mixed,)), WRITE, WRITE)), {1, 2})

    def test_invalid_projections(self):
        for item in [P("call", "root"), P("call", "missing"), P("write", "other"),
                     P("break"), P("loop", -1, (WRITE,)), P("choice", children=(WRITE,))]:
            with self.subTest(item=item), self.assertRaises(ValueError):
                run(item)

    def test_one_less_tick_round_preserves_graph_but_changes_counts(self):
        file = ROOT / "contracts/dlmm_hooks/hook_manager.ko"
        code = self.snapshot.sources[file]
        revised = code.replace(b"range(64) invariant(executed", b"range(63) invariant(executed")
        snapshot = replace(self.snapshot, sources={**self.snapshot.sources, file: revised})
        self.assertEqual(pc.graph(snapshot), self.nodes)
        self.assertEqual(pc.counts(paths(snapshot, self.nodes), {TICK})[TICK], {0, *range(2, 253)})
        with self.assertRaisesRegex(ValueError, "PathInventory"):
            pc.check(snapshot)

    def test_inventory_drift(self):
        raw = pc.INVENTORY.read_bytes()
        row = b'  ("vaults.manager.deposit",[(2,2)]),\n'
        with patch.object(pc, "INVENTORY") as inventory:
            for old, new in [(row, b""), (row, row * 2), (row, row.replace(b"2,2", b"1,2")),
                             (b"(0,0),(2,256)", b"(0,256)"),
                             (b"vaults.manager.deposit", b"vaults.manager.extra")]:
                with self.subTest(change=new):
                    self.assertEqual(raw.count(old), 1)
                    inventory.read_bytes.return_value = raw.replace(old, new)
                    with self.assertRaisesRegex(ValueError, "PathInventory"):
                        pc.check(self.snapshot)

    def test_nonwriters_require_exactly_zero(self):
        quiet = next(k for k in self.public if self.results[k] == {0})
        for change in [P("reject"), WRITE]:
            altered = {**self.table, quiet: change}
            with self.subTest(change=change), patch.object(pc, "paths", return_value=altered):
                with self.assertRaises(ValueError):
                    pc.check(self.snapshot)


if __name__ == "__main__":
    unittest.main()
