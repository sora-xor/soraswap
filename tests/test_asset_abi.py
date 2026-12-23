# SPDX-License-Identifier: Apache-2.0
"""Offline checks of the source signatures and synthetic compiler manifests."""
from collections import Counter
from dataclasses import replace
import json
from pathlib import Path
import sys
import tempfile
import tomllib
import unittest
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
import asset_abi as abi
import check_asset_access as access


class AssetABI(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.snapshot = access.Snapshot.read(ROOT)
        cls.nodes = access.graph(cls.snapshot)
        cls.entries = abi.signatures(cls.snapshot, cls.nodes)

    def test_source_inventory(self):
        with patch.object(abi, "_compiled", side_effect=AssertionError("unexpected manifest read")):
            self.assertEqual(abi.check(self.snapshot, self.nodes), 87)
        self.assertEqual(self.entries.keys(), set().union(*self.snapshot.origins().values()))
        self.assertEqual(Counter(ty for args in self.entries.values() for _, ty in args),
                         dict(quantity=68, Name=55, int=55, AccountId=7,
                              AssetDefinitionId=7, decimal=3, DomainId=1))
        self.assertEqual({root for root, args in self.entries.items() if not args}, {
            "perps.perps_engine.native_lifecycle_tick", "dlmm_hooks.hook_manager.native_twamm_tick",
            "escrow.conditional_escrow.native_by_call_settle"})
        self.assertEqual(self.entries["vaults.manager.deposit"], [("vault_id", "Name"), ("amount", "quantity")])
        self.assertEqual(self.entries["launchpad.sale_factory.create_token_sale"][:5], [
            ("sale", "Name"), ("owning_domain", "DomainId"), ("sale_asset", "AssetDefinitionId"),
            ("payment_asset", "AssetDefinitionId"), ("treasury", "AccountId")])
        self.assertEqual([key for key, _ in self.entries["n3x.n3x_hub.deposit_and_mint"]],
                         ["usdt_in", "usdc_in", "kusd_in"])

    def test_source_drift(self):
        path = ROOT / "contracts/vaults/manager.ko"
        src = self.snapshot.sources[path].decode()
        target = "fn deposit(Name vault_id, quantity amount)"
        self.assertEqual(src.count(target), 1)
        for args, error in [
            ("quantity amount, Name vault_id", "stale"),
            ("Name vault_id, decimal amount", "stale"),
            ("Name vault_id, quantity value", "stale"),
            ("Name vault_id", "stale"),
            ("Name vault_id, quantity vault_id", "duplicate"),
            ("Name vault_id, Unknown amount", "unreviewed"),
            ("Name vault_id quantity amount", "unreviewed"),
            ("Name vault_id, quantity amount = 0", "unreviewed"),
        ]:
            code = src.replace(target, f"fn deposit({args})")
            changed = replace(self.snapshot, sources={**self.snapshot.sources, path: code.encode()})
            with self.subTest(args=args), self.assertRaisesRegex(ValueError, error):
                abi.check(changed, self.nodes)

    def test_missing_writer_or_projection(self):
        roots = self.snapshot.asset_roots.replace(b'"fund_reserve", ', b"")
        with self.assertRaisesRegex(ValueError, "inventory"):
            abi.check(replace(self.snapshot, asset_roots=roots), self.nodes)
        with patch.object(abi, "OUTPUT") as reviewed:
            reviewed.is_file.return_value = False
            with self.assertRaisesRegex(ValueError, "missing"):
                abi.check(self.snapshot, self.nodes)
            reviewed.is_file.return_value = True
            reviewed.read_bytes.return_value = abi.render(self.entries).replace(".quantity", ".integer", 1).encode()
            with self.assertRaisesRegex(ValueError, "stale"):
                abi.check(self.snapshot, self.nodes)

    def manifests(self, directory):
        """Generate test inputs in isolation, with no dependence on artifacts/."""
        policy = tomllib.loads(self.snapshot.policy.decode())
        for contract, info in policy.items():
            file = directory / (contract.replace(".", "/") + ".manifest.json")
            file.parent.mkdir(exist_ok=True)
            entrypoints = []
            for name, node in self.nodes.items():
                if not name.startswith(contract + ".") or node.kind == "private":
                    continue
                args = self.entries.get(name, [])
                fields = [{"name": key, "ty": {"nodes": [{"kind": "Leaf", "value": {
                    "kind": ty[0].upper() + ty[1:], "value": None}}]}} for key, ty in args]
                entrypoints.append(dict(
                    name=name.split(".")[-1], kind={"kind": node.kind.capitalize(), "value": None},
                    params=[{"name": key, "type_name": ty} for key, ty in args],
                    argument_schema={"fields": fields} if fields else None))
            file.write_text(json.dumps(dict(seiyaku_name=info["seiyaku"], entrypoints=entrypoints)))

    def test_manifest_inventory(self):
        with tempfile.TemporaryDirectory() as tmp:
            directory = Path(tmp)
            self.manifests(directory)
            self.assertEqual(len(list(directory.rglob("*.manifest.json"))), 20)
            self.assertEqual(abi.check(self.snapshot, self.nodes, directory), 87)
            # Even the contract without a principal writer is required.
            file = directory / "automation/job_queue.manifest.json"
            extra = directory / "extra.manifest.json"
            extra.write_bytes(file.read_bytes())
            with self.assertRaisesRegex(ValueError, "inventory"):
                abi.check(self.snapshot, self.nodes, directory)
            extra.unlink()
            file.unlink()
            with self.assertRaisesRegex(ValueError, "inventory"):
                abi.check(self.snapshot, self.nodes, directory)

    def test_compiled_mutations(self):
        with tempfile.TemporaryDirectory() as tmp:
            directory = Path(tmp)
            self.manifests(directory)
            file = directory / "vaults/manager.manifest.json"
            original = file.read_bytes()
            for error, mutate in [
                ("invalid contract", lambda doc, ep: doc.update(seiyaku_name="Other")),
                ("duplicate", lambda doc, ep: doc["entrypoints"].append(ep)),
                ("missing", lambda doc, ep: doc["entrypoints"].remove(ep)),
                ("kind", lambda doc, ep: ep["kind"].update(kind="View")),
                ("params", lambda doc, ep: ep["params"].reverse()),
                ("params", lambda doc, ep: ep["params"][1].update(type_name="decimal")),
                ("argument_schema", lambda doc, ep: ep["argument_schema"]["fields"].reverse()),
                ("argument_schema", lambda doc, ep: ep["argument_schema"]["fields"][0].update(name="other")),
                ("argument_schema", lambda doc, ep: ep["argument_schema"]["fields"][1]["ty"]["nodes"].clear()),
                ("argument_schema", lambda doc, ep: ep["argument_schema"]["fields"][0]["ty"]["nodes"][0]
                 ["value"].update(kind="AccountId")),
            ]:
                data = json.loads(original)
                deposit = next(e for e in data["entrypoints"] if e["name"] == "deposit")
                mutate(data, deposit)
                file.write_text(json.dumps(data))
                with self.subTest(change=mutate), self.assertRaisesRegex(ValueError, error):
                    abi.check(self.snapshot, self.nodes, directory)
            file.write_bytes(b'{"entrypoints":[],' + original[1:])
            with self.assertRaisesRegex(ValueError, "duplicate compiled JSON"):
                abi.check(self.snapshot, self.nodes, directory)

    def test_empty_schema_is_explicit_null(self):
        with tempfile.TemporaryDirectory() as tmp:
            directory = Path(tmp)
            self.manifests(directory)
            file = directory / "perps/perps_engine.manifest.json"
            data = json.loads(file.read_bytes())
            tick = next(e for e in data["entrypoints"] if e["name"] == "native_lifecycle_tick")
            self.assertIsNone(tick.pop("argument_schema"))
            for change in [{}, {"argument_schema": {"fields": []}}]:
                tick.update(change)
                file.write_text(json.dumps(data))
                with self.subTest(change=change), self.assertRaisesRegex(ValueError, "argument_schema"):
                    abi.check(self.snapshot, self.nodes, directory)


if __name__ == "__main__":
    unittest.main()
