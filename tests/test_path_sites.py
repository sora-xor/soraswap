# SPDX-License-Identifier: Apache-2.0
"""Independent checks of the operation kinds and their possible source sites."""
from collections import Counter
from pathlib import Path
import sys
import unittest
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
import check_path_sites as ps
from asset_paths import Path as P, SKIP, paths
from check_path_counts import counts

WRITE = P("write", "transfer")
CALL = P("call", "helper")
T = ("transfer",)


def seq(*parts):
    return P("seq", children=parts)


def choice(yes, no):
    return P("choice", children=(yes, no))


def run(body, **helpers):
    return ps.words({"root": body, **helpers}, "root")


def site(i):
    return ps.Site(("root",), i, "transfer")


class PathSites(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.snapshot = ps.Snapshot.read(ROOT)
        nodes = ps.graph(cls.snapshot)
        cls.table = paths(cls.snapshot, nodes)
        cls.public = {name for name, node in nodes.items() if node.kind != "private"}
        cls.results = {name: ps.words(cls.table, name) for name in cls.public - {ps.TICK}}

    def test_inventory(self):
        self.assertEqual(len(self.results), 369)
        ps.check(self.snapshot)
        writers = {n for n, g in self.results.items() if g.keys() != {()}}
        unique = {n for n, g in self.results.items() if all(len(w) == 1 for w in g.values())}
        self.assertEqual(len(writers), 86)
        self.assertEqual(len(unique), 345)
        self.assertEqual(len(writers & unique), 62)
        self.assertEqual(len(writers - unique), 24)
        sizes = Counter(len(w) for g in self.results.values() for w in g.values())
        self.assertEqual(sizes[1], 433)
        self.assertEqual(sum(sizes.values()) - sizes[1], 51)
        self.assertEqual(sizes, {1: 433, 2: 19, 3: 10, 4: 7, 5: 2, 6: 3, 8: 2,
                                 10: 2, 15: 2, 16: 1, 20: 1, 22: 1, 26: 1})
        self.assertEqual(sum(k * n for k, n in sizes.items()), 707)
        peak = self.results["perps.perps_engine.run_liquidation_pass"]
        self.assertEqual([len(peak[T * i]) for i in range(9)], [1, 2, 4, 8, 16, 26, 22, 8, 1])

    def test_counts_include_the_excluded_tick(self):
        widths = counts(self.table, self.public)
        self.assertEqual(widths.pop(ps.TICK), {0, *range(2, 257)})
        self.assertEqual(widths, {name: set(map(len, g)) for name, g in self.results.items()})
        with self.assertRaisesRegex(ValueError, "excluded"):
            ps.words(self.table, ps.TICK)

    def test_an_extra_route_can_preserve_counts_and_kinds(self):
        name = "cover.policy_manager.fund_reserve"
        original = self.table[name]
        changed = {**self.table, name: choice(original, original)}
        self.assertEqual(counts(changed, {name}), counts(self.table, {name}))
        self.assertEqual(ps.words(changed, name).keys(), self.results[name].keys())
        self.assertEqual(len(ps.words(changed, name)[T]), 2)
        with patch.object(ps, "paths", return_value=changed), self.assertRaisesRegex(ValueError, "census"):
            ps.check(self.snapshot)

    def test_inventory_drift(self):
        raw = ps.INVENTORY.read_bytes()
        row = b'  ("batch_amm.epoch_auction.cancel_order",[.transfer],2),\n'
        self.assertEqual(raw.count(row), 1)
        with patch.object(ps, "INVENTORY") as inventory:
            for altered in [b"", row * 2, row.replace(b"2", b"3"), row.replace(b".transfer", b".burn")]:
                with self.subTest(row=altered), self.assertRaisesRegex(ValueError, "SiteInventory"):
                    inventory.read_bytes.return_value = raw.replace(row, altered)
                    ps.check(self.snapshot)

    def test_direct_sites_and_operation_order(self):
        self.assertEqual(run(choice(WRITE, WRITE)), {T: {(site(0),), (site(1),)}})
        self.assertEqual(run(seq(choice(WRITE, SKIP), P("write", "mint"))), {
            ("mint",): {(ps.Site(("root",), 1, "mint"),)},
            ("transfer", "mint"): {(site(0), ps.Site(("root",), 1, "mint"))},
        })
        groups = self.results["n3x.n3x_hub.burn_and_redeem"]
        self.assertEqual({tuple(s.ordinal for s in xs) for xs in groups[("burn", *T, *T)]},
                         {(0, 1, 2), (0, 1, 3), (0, 2, 3)})

    def test_call_labels_and_local_ordinals(self):
        # Equal subtrees still occupy different lexical call sites. A
        # helper returns to its caller and starts its own ordinals at zero.
        body = seq(WRITE, choice(CALL, CALL), WRITE)
        groups = run(body, helper=seq(P("call", "leaf"), P("return"), WRITE), leaf=WRITE)
        self.assertEqual(groups, {T * 3: {
            (site(0), ps.Site(("leaf#0", f"helper#{i}", "root"), 0, "transfer"), site(1))
            for i in range(2)
        }})
        self.assertEqual(run(seq(CALL, CALL), helper=WRITE), {
            T * 2: {tuple(ps.Site((f"helper#{i}", "root"), 0, "transfer") for i in range(2))}
        })

    def test_imported_router_words_keep_their_direction(self):
        root = "dlmm.dlmm_router.route_swap"
        router = ("dlmm.dlmm_router.route_swap_impl#0", root)
        expected = set()
        for i, branch in enumerate(("base", "quote")):
            stack = ("dlmm.dlmm_pool.swap_direction#0",
                     f"dlmm.dlmm_pool.swap_exact_in_{branch}#{i}", *router)
            pair = tuple(ps.Site((f"dlmm.dlmm_pool.move_asset_if_needed#{j}", *stack), 0, "transfer")
                         for j in range(2))
            expected.add((ps.Site(router, 2 * i, "transfer"), *pair, ps.Site(router, 2 * i + 1, "transfer")))
        self.assertEqual(self.results[root][T * 4], expected)

    def test_auction_return_prevents_cross_branch_pairs(self):
        root = "batch_amm.epoch_auction.settle_order"
        move = "batch_amm.epoch_auction.move_asset_if_needed"
        sites = [ps.Site((f"{move}#{i}", root), 0, "transfer") for i in range(4)]
        self.assertEqual(self.results[root], {
            (): {()}, T: {(s,) for s in sites}, T * 2: {(sites[0], sites[1]), (sites[2], sites[3])},
        })

    def test_rejection_and_return_preserve_lexical_numbering(self):
        body = seq(choice(seq(WRITE, P("reject")), seq(P("return"), WRITE)), WRITE)
        self.assertEqual(run(body), {(): {()}})
        self.assertEqual(run(choice(body, WRITE)), {(): {()}, T: {(site(3),)}})
        self.assertEqual(run(seq(WRITE, P("reject"))), {})
        self.assertEqual(run(seq(P("loop", 0, (WRITE,)), WRITE)), {T: {(site(1),)}})

    def test_fixed_and_short_loops_deduplicate_whole_words(self):
        self.assertEqual(run(P("loop", 3, (WRITE,))), {T * 3: {(site(0),) * 3}})
        short = {T * i: {(site(0),) * i} for i in range(4)}
        self.assertEqual(run(P("upto", 3, (WRITE,))), short)
        self.assertEqual(run(P("loop", 3, (choice(WRITE, SKIP),))), short)
        self.assertEqual(run(P("upto", 3, (choice(WRITE, SKIP),))), short)
        self.assertEqual(run(P("upto", 3, (P("reject"),))), {(): {()}})

    def test_break_and_return_are_distinct_until_scope_exit(self):
        inner = P("loop", 5, (seq(WRITE, P("break"), WRITE),))
        outer = P("loop", 2, (seq(inner, WRITE),))
        self.assertEqual(run(seq(outer, WRITE)), {T * 5: {tuple(site(i) for i in (0, 2, 0, 2, 3))}})
        branch = seq(WRITE, choice(P("return"), P("break")))
        self.assertEqual(run(seq(P("loop", 3, (branch,)), WRITE)),
                         {T: {(site(0),)}, T * 2: {(site(0), site(1))}})

    def test_invalid_routes(self):
        for bad in (P("call", "missing"), P("call", "root"), P("write", "typo"),
                    P("break"), P("upto", -1, (WRITE,)), P("choice", children=(WRITE,))):
            with self.subTest(path=bad), self.assertRaises(ValueError):
                run(bad)
        with self.assertRaises(ValueError):
            run(CALL, helper=SKIP)
        with self.assertRaises(ValueError):
            run(CALL, helper=P("call", "root"))


if __name__ == "__main__":
    unittest.main()
