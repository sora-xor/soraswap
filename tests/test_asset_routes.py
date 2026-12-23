# SPDX-License-Identifier: Apache-2.0
"""Check the reviewed routes and changes invisible in a flat inventory."""
from dataclasses import replace
from pathlib import Path
import re
import sys
import unittest
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
import asset_routes as routes
import check_asset_access as access


class AssetRoutes(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.snapshot = access.Snapshot.read(ROOT)
        cls.nodes = access.graph(cls.snapshot)
        cls.source = routes.OUTPUT.read_text(encoding="utf-8")

    def test_complete_topological_references(self):
        refs = routes.references(self.snapshot, self.nodes)
        self.assertEqual(refs.keys(), self.nodes.keys())
        self.assertEqual(len(refs), 731)
        writers = {name for name, node in self.nodes.items() if node.direct}
        while more := {name for name, node in self.nodes.items() if writers.intersection(node.calls)} - writers:
            writers |= more
        self.assertEqual(len(writers), 125)
        seen = set()
        for name, body in re.findall(r"def «([^»]+)» : Code :=\n(.+?)\n\n", self.source, re.S):
            self.assertNotIn(name, seen)
            self.assertEqual(refs[name], f"SoraSwap.AssetRoutes.«{name}»")
            node = self.nodes[name]
            writes = re.findall(r"\.write (\d+) \.(\w+)", body)
            self.assertEqual(writes, [(str(i), op) for i, op in enumerate(node.direct)])
            calls = re.findall(r'\.call "([^"]+)"\s+«([^»]+)»', body)
            expected = [c for c in node.calls if c in writers]
            self.assertEqual(calls, [(f"{c}#{i}", c) for i, c in enumerate(expected)])
            self.assertTrue(all(c in seen for _, c in calls))
            seen.add(name)
        self.assertEqual(seen, writers)
        self.assertEqual({name for name, ref in refs.items() if ref == ".skip"}, refs.keys() - writers)

    def test_render_is_stable_and_right_associated(self):
        reverse = dict(reversed(list(self.nodes.items())))
        source = routes.render(self.snapshot, reverse)
        self.assertEqual(source, self.source)
        compact = " ".join(source.split())
        self.assertIn('def «launchpad.sale_factory.create_token_sale» : Code := '
                      '.seq (.write 0 .register) (.seq (.write 1 .mint) '
                      '(.call "launchpad.sale_factory.move_asset_if_needed#0" '
                      '«launchpad.sale_factory.move_asset_if_needed»))', compact)
        self.assertEqual((compact.count(".loop 64 "), compact.count(".upto 64 "),
                          compact.count(".upto 4 "), compact.count(".brk"),
                          compact.count(".ret"), compact.count(".reject")), (1, 1, 2, 5, 91, 12))

    def changed(self, path, old, new):
        file = ROOT / "contracts" / path
        code = self.snapshot.sources[file].decode()
        self.assertEqual(code.count(old), 1)
        sources = {**self.snapshot.sources, file: code.replace(old, new).encode()}
        return replace(self.snapshot, sources=sources)

    def test_branch_loop_and_break_drift(self):
        for path, old, new in [
            ("bridge/sccp_bridge.ko", "} else {\n            ledger::asset::burn(",
             "} if amount > 0 {\n            ledger::asset::burn("),
            ("dlmm_hooks/hook_manager.ko", "range(64) invariant(executed", "range(63) invariant(executed"),
            ("dlmm_hooks/hook_manager.ko", "if handled >= most {\n                break;",
             "if handled >= most {\n                return executed;"),
        ]:
            with self.subTest(change=new):
                snapshot = self.changed(path, old, new)
                self.assertEqual(access.graph(snapshot), self.nodes)
                with self.assertRaisesRegex(ValueError, "stale"):
                    routes.references(snapshot, self.nodes)

    def test_direct_write_moves_past_dispatch(self):
        path = "dlmm/dlmm_router.ko"
        code = self.snapshot.sources[ROOT / "contracts" / path].decode()
        move = code.index("ledger::asset::transfer(")
        call = code.index("let amount_out = DlmmPool::at", move)
        end = code.index(";", call) + 1
        snapshot = self.changed(path, code[move:end], code[call:end] + "\n" + code[move:call])
        self.assertEqual(access.graph(snapshot), self.nodes)
        with self.assertRaisesRegex(ValueError, "stale"):
            routes.references(snapshot, self.nodes)

    def test_different_helper_with_same_kind(self):
        snapshot = self.changed("dlmm/dlmm_router.ko", ").swap_exact_in_base(", ").swap_exact_in_quote(")
        nodes = access.graph(snapshot)
        self.assertEqual(nodes["dlmm.dlmm_pool.swap_exact_in_base"],
                         nodes["dlmm.dlmm_pool.swap_exact_in_quote"])
        with self.assertRaisesRegex(ValueError, "stale"):
            routes.references(snapshot, nodes)

    def test_missing_or_changed_reviewed_file(self):
        with patch.object(routes, "OUTPUT") as output:
            output.is_file.return_value = False
            with self.assertRaisesRegex(ValueError, "missing"):
                routes.references(self.snapshot, self.nodes)
            output.is_file.return_value = True
            for change in [
                self.source.replace("def «cover.policy_manager.move_asset»", "def «missing»"),
                self.source.replace(".write 3 .transfer", ".write 2 .transfer"),
                self.source.replace('move_asset_if_needed#1"', 'move_asset_if_needed#0"'),
                self.source.replace("\n", "\r\n"),
            ]:
                output.read_bytes.return_value = change.encode()
                with self.assertRaisesRegex(ValueError, "stale"):
                    routes.references(self.snapshot, self.nodes)


if __name__ == "__main__":
    unittest.main()
