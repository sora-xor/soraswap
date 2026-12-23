# SPDX-License-Identifier: Apache-2.0
"""Structural controls for the ordered principal action projection."""
from collections import Counter
from dataclasses import replace
from pathlib import Path
import sys
import unittest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
import check_asset_access as access
import asset_paths as paths
from verify_contract_proofs import effects

P = paths.Path


def walk(tree):
    yield tree
    for child in tree.children:
        yield from walk(child)


def sample(body):
    """Exercise only source extraction, without compiling the synthetic snippets."""
    source = f"""
        seiyaku Sample {{
            fn pure() {{ return 0; }}
            fn one() {{ ledger::asset::mint(); }}
            fn two() {{ one(); one(); }}
            kotoage fn main() authorize(AssetOps) {{ {body} }}
        }}
    """
    snapshot = access.Snapshot(
        b'[[contracts]]\nname="toy.example"\nsource="contracts/sample.ko"\n', b"", b"",
        {ROOT / "contracts/sample.ko": source.encode()})
    nodes = access.extract("toy.example", source, effects(source))
    return paths.paths(snapshot, nodes)["toy.example.main"]


class AssetPaths(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.snapshot = access.Snapshot.read(ROOT)
        cls.nodes = access.graph(cls.snapshot)
        cls.paths = paths.paths(cls.snapshot, cls.nodes)

    def mutate(self, path, before, after):
        src = ROOT / "contracts" / path
        code = self.snapshot.sources[src].decode()
        self.assertIn(before, code)
        return replace(self.snapshot, sources={
            **self.snapshot.sources, src: code.replace(before, after).encode(),
        })

    def test_complete_inventory(self):
        self.assertEqual(self.nodes.keys(), self.paths.keys())
        writers = {name for name, fn in self.nodes.items() if fn.direct}
        while True:
            additional = {name for name, fn in self.nodes.items() if writers.intersection(fn.calls)}
            if additional <= writers:
                break
            writers |= additional
        self.assertEqual(writers, {name for name, p in self.paths.items() if p.kind != "skip"})
        self.assertEqual((len(self.paths), len(writers)), (737, 127))
        for name, tree in self.paths.items():
            with self.subTest(root=name):
                self.assertEqual([p.value for p in walk(tree) if p.kind == "write"], self.nodes[name].direct)
                self.assertEqual([p.value for p in walk(tree) if p.kind == "call"],
                                 [c for c in self.nodes[name].calls if c in writers])
        counts = Counter(p.kind for tree in self.paths.values() for p in walk(tree))
        self.assertEqual(counts, dict(call=121, write=42, seq=89, choice=81, skip=677, loop=1,
                                      upto=3, reject=12, **{"return": 92, "break": 5}))

    def test_interleaved_dispatch_and_early_return(self):
        move = P("write", "transfer")
        base = P("call", "dlmm.dlmm_pool.swap_exact_in_base")
        quote = P("call", "dlmm.dlmm_pool.swap_exact_in_quote")
        first = P("seq", children=(move, base, move, P("return")))
        self.assertEqual(self.paths["dlmm.dlmm_router.route_swap_impl"],
                         P("seq", children=(P("choice", children=(first, P("skip"))),
                                            move, quote, move, P("return"))))
        self.assertEqual(self.paths["launchpad.sale_factory.activate_seed"], P("seq", children=(
            P("call", "launchpad.liquidity_executor.seed_liquidity"),
            P("call", "launchpad.sale_factory.move_asset_if_needed"), P("return"))))
        self.assertEqual(self.paths["launchpad.sale_factory.create_token_sale"], P("seq", children=(
            P("write", "register"), P("write", "mint"),
            P("call", "launchpad.sale_factory.move_asset_if_needed"))))

    def test_exclusive_and_rejecting_paths(self):
        bridge = P("call", "bridge.sccp_bridge.move_asset_if_needed")
        self.assertEqual(self.paths["bridge.sccp_bridge.spend_outbound"],
                         P("choice", children=(bridge, P("write", "burn"))))
        self.assertEqual(self.paths["bridge.sccp_bridge.settle_inbound"],
                         P("choice", children=(P("choice", children=(bridge, P("skip"))),
                                               P("write", "mint"))))
        # The two match expressions in prove(...) contribute no actions.
        self.assertEqual(self.paths["margin.portfolio_margin.move_market_collateral"],
                         P("choice", children=(P("write", "transfer"), P("reject"))))
        self.assertEqual(self.paths["escrow.conditional_escrow.native_by_call_settle"].children[-2:],
                         (P("reject"), P("return")))

    def test_literal_and_collection_bounds(self):
        for name, count, action in [
            ("perps.perps_engine.run_liquidation_pass", 4, "perps.perps_engine.process_liquidation_candidate"),
            ("perps.perps_engine.native_lifecycle_tick", 4,
             "perps.perps_engine.process_liquidation_candidate_native"),
            ("dlmm.dlmm_pool.swap_direction", 64, None),
        ]:
            with self.subTest(root=name):
                loops = [p for p in walk(self.paths[name]) if p.kind == "upto"]
                self.assertEqual(loops, [P("upto", count, (P("call", action) if action else P("skip"),))])
        tick = self.paths["dlmm_hooks.hook_manager.native_twamm_tick"]
        [loop] = [p for p in walk(tick) if p.kind == "loop"]
        self.assertEqual(loop.value, 64)
        self.assertEqual(sum(p.kind == "break" for p in walk(loop)), 5)
        self.assertIn(P("call", "dlmm_hooks.hook_manager.settle_twamm_slice"), list(walk(loop)))

    def test_collection_bounds_fail_closed(self):
        for path, before, after in [
            ("perps/perps_engine.ko", "-> List<int, 4>", "-> List<int, 5>"),
            ("perps/perps_engine.ko", "limit: max_positions);", "limit: max_positions + 1);"),
            ("perps/perps_engine.ko", "limit: PerpsLifecycleMaxItems);", "limit: 1);"),
            ("perps/perps_engine.ko", "for position_id in candidates", "for position_id in unchecked"),
            ("perps/perps_engine.ko", "let candidates = begin_liquidation_scan",
             "var candidates = begin_liquidation_scan"),
            ("dlmm/dlmm_pool.ko", "List<(int, quantity, quantity, quantity), 64>)",
             "List<(int, quantity, quantity, quantity), 65>)"),
            ("dlmm/dlmm_pool.ko", "for fill in plan.2", "for fill in plan.1"),
            ("dlmm/dlmm_pool.ko", "let plan = swap_plan(amount_in,", "let plan = swap_plan(min_out,"),
        ]:
            with self.subTest(change=before):
                snapshot = self.mutate(path, before, after)
                with self.assertRaisesRegex(ValueError, "changed list"):
                    paths.paths(snapshot, self.nodes)

    def test_disagreement_with_graph(self):
        name = "dlmm.dlmm_router.route_swap_impl"
        current = self.nodes[name]
        for change in [
            {"calls": current.calls[::-1]},
            {"calls": current.calls + ["dlmm.dlmm_pool.swap_exact_in_quote"]},
            {"calls": current.calls + [name]},
            {"calls": ["missing.target"]},
            {"direct": current.direct[:-1]},
            {"direct": ["burn", *current.direct[1:]]},
            {"role": "entry"},
        ]:
            with self.subTest(change=change), self.assertRaises(ValueError):
                paths.paths(self.snapshot, {**self.nodes, name: replace(current, **change)})
        changed = self.mutate("dlmm/dlmm_router.ko", "DlmmPool::at(address: PoolContract)",
                              "DlmmPool::at(address: OtherContract)")
        with self.assertRaisesRegex(ValueError, "dispatch"):
            paths.paths(changed, self.nodes)

    def test_direct_and_transitive_order(self):
        one = P("call", "toy.example.one")
        two = P("call", "toy.example.two")
        burn = P("write", "burn")
        # The direct-write and call inventories coincide for both snippets.
        first = sample('pure(); two(); ledger::asset::burn(); return one();')
        second = sample('ledger::asset::burn(); two(); return one();')
        self.assertEqual(first, P("seq", children=(two, burn, one, P("return"))))
        self.assertEqual(second, P("seq", children=(burn, two, one, P("return"))))
        self.assertEqual(sample("one(); one();"), P("seq", children=(one, one)))
        self.assertEqual(sample('/* one(); */ let text = "if { two(); }"; one(); // two();\n'), one)

    def test_nested_control(self):
        one = P("call", "toy.example.one")
        two = P("call", "toy.example.two")
        self.assertEqual(sample("""
            for i in range(2) invariant(i <= 2) {
                if ready { break; } else if later { one(); } else { return two(); }
            }
            require((false), Error::Abort);
        """), P("seq", children=(
            P("loop", 2, (P("choice", children=(P("break"), P("choice", children=(
                one, P("seq", children=(two, P("return"))))))),)),
            P("reject"))))

    def test_unsupported_writer_contexts(self):
        for expression in [
            "if one() { two(); }", "let a = ready ? one() : two();",
            "let a = ready && one();", "let a = ready ? one() : 0;",
            "let a = one() + 2;", "let a = pure(one());", "let a = one() + one();",
            "prove(one());", "require(one(), Error::Abort);", "let f = one;",
            "self.one();", "other::one();", "for i in range(limit) { two(); }",
            "for i in range(2) invariant(one()) { two(); }", "for i in unbounded { two(); }",
            "for i in range(4) { continue; two(); }", "break; one();",
            "match x { Option::some(a) => one(), _ => 0 };",
            "let a = one()",
        ]:
            with self.subTest(source=expression), self.assertRaises(ValueError):
                sample(expression)
