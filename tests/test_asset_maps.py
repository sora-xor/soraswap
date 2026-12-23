# SPDX-License-Identifier: Apache-2.0
"""Check the scoped projection of account and asset map operands in memory."""
from collections import Counter
from dataclasses import replace
from pathlib import Path
import sys
import unittest
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
import asset_maps as maps
import check_asset_access as access


class AssetMaps(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.snapshot = access.Snapshot.read(ROOT)
        cls.nodes = access.graph(cls.snapshot)
        cls.projection = maps.Projection(cls.snapshot, cls.nodes)

    def edited(self, file, old, new):
        path = ROOT / "contracts" / file
        text = self.snapshot.sources[path].decode()
        self.assertIn(old, text)
        return replace(self.snapshot, sources={**self.snapshot.sources, path: text.replace(old, new, 1).encode()})

    def reject(self, file, old, new, error):
        with self.subTest(file=file, replacement=new):
            changed = self.edited(file, old, new)
            with self.assertRaisesRegex(ValueError, error):
                maps.check(changed, access.graph(changed))

    def test_inventory(self):
        self.assertEqual(maps.check(self.snapshot, self.nodes), 67)
        p = self.projection
        rows = [rule for root in p.params if root.rsplit(".", 1)[0] in maps.OWNERS
                for rule in p.walk(root)]
        self.assertEqual({r.root.rsplit(".", 1)[0] for r in rows}, maps.OWNERS)
        self.assertEqual(len({r.root for r in rows}), 42)
        self.assertEqual(len({r.writer for r in rows}), 37)
        self.assertEqual(Counter((r.key.split()[0], r.result) for r in rows), {
            (".signed", "account"): 29, (".signed", "asset"): 29,
            (".indirect", "account"): 4, (".indirect", "asset"): 6,
            (".observed", "account"): 3, (".observed", "asset"): 1,
        })
        self.assertEqual(Counter(r.fallback.split()[0] for r in rows),
                         {".required": 36, ".authority": 11, ".scalar": 16, ".alternate": 9})
        index = sorted(set(rows), key=lambda r: (r.root, r.writer, r.expression))
        self.assertEqual(maps.render(index), maps.OUTPUT.read_text())

    def test_read_identity_and_type(self):
        file = "vaults/manager.ko"
        # Swapping these reads leaves both call edges and direct writes unchanged.
        old = "let underlying_asset = VaultUnderlyingAsset"
        changed = self.edited(file, old, "let underlying_asset = VaultShareAsset")
        self.assertEqual(access.graph(changed), self.nodes)
        self.assertEqual(maps.ab.bindings(changed, self.nodes), self.projection.bindings)
        with self.assertRaisesRegex(ValueError, "stale AssetMaps"):
            maps.check(changed, self.nodes)
        state = "state StateMap<Name, AssetDefinitionId> VaultUnderlyingAsset;"
        self.reject(file, state, state + " " + state, "unsupported map declaration")
        self.reject(file, state, "state StateMap<Name, AccountId> VaultUnderlyingAsset;", "invalid map type")
        self.reject(file, state, "state StateMap<int, AssetDefinitionId> VaultUnderlyingAsset;", "unexpected key selection")
        self.reject(file, old, "let VaultUnderlyingAsset = VaultShareAsset; " + old, "shadowed writer operand")

    def test_alias_scope(self):
        file = "vaults/manager.ko"
        alias = ("let underlying_asset = VaultUnderlyingAsset\n"
                 "            .get(key: vault_id)\n"
                 "            .expect(VaultError::IncompleteVaultConfiguration);")
        for replacement, error in [
            ("if true { " + alias + " }", "outside binding scope"),
            (alias + " let underlying_asset = share_asset;", "expected exactly one binding"),
            (alias + " underlying_asset = share_asset;", "reassigned writer operand"),
            (alias + " if true { var underlying_asset = share_asset; }", "shadowed writer operand"),
            (alias.replace("let", "var"), "expected exactly one binding"),
        ]:
            self.reject(file, alias, replacement, error)
        indirect = "let vault_id = RequestVault.get(key: request_id).unwrap_or(default: request_id);"
        self.reject(file, indirect, indirect + " vault_id = request_id;", "reassigned writer operand")
        self.reject(file, indirect, indirect.replace("default: request_id", "default: vault_id"),
                    "unexpected key default")

    def test_helper_and_default(self):
        file = "bridge/sccp_bridge.ko"
        self.reject(file, "fn route_vault_value(Name route)", "fn route_vault_value(Name other)",
                    "unreviewed map helper")
        self.reject(file, "return RouteVaultAccount.get(route).unwrap_or(TreasuryAccount);",
                    "return RouteVaultAccount.get(route).unwrap_or(BridgeOwner);", "unreviewed map helper")
        file = "launchpad/sale_factory.ko"
        self.reject(file, 'Name::parse("missing")', 'Name::parse("other")', "unreviewed map helper")
        self.reject(file, 'let asset = AssetDefinitionId::parse("62Fk4FPcMuLvW5QjDGNF2a4jAmjM");',
                    'let asset = AssetDefinitionId::parse("other");', "unreviewed map helper")

    def test_external_observations(self):
        file = "escrow/conditional_escrow.ko"
        self.reject(file, 'trigger_event.get_name(Name::parse("escrow_id"))',
                    'trigger_event.get_name(Name::parse("other"))', "unexpected trigger key")
        branch = "if let Option::some(asset) = EscrowAsset.get(key: escrow_id) {"
        self.reject(file, branch, branch + " asset = other;", "reassigned writer operand")
        loop = "for position_id in candidates {"
        for replacement in (" let position_id = market_id;", " position_id = market_id;"):
            self.reject("perps/perps_engine.ko", loop, loop + replacement,
                        "shadowed writer operand|reassigned writer operand")

    def test_import_boundary(self):
        table = dict(self.projection.bindings)
        name = "dlmm.dlmm_router.route_swap_impl"
        table[name] = replace(table[name], calls=[("vaults.manager.deposit", [])])
        with patch.object(maps.ab, "bindings", return_value=table):
            with self.assertRaisesRegex(ValueError, "unreviewed import"):
                maps.Projection(self.snapshot, self.nodes)


if __name__ == "__main__":
    unittest.main()
