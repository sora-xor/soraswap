# SPDX-License-Identifier: Apache-2.0
"""Check bridge postconditions, their Lean translation and the staged proof inputs."""
from pathlib import Path
import sys
import unittest
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
import bridge_clauses as g
import check_bridge_postconditions as bridge


class BridgePostconditions(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.snapshot = bridge.proofs.Snapshot.read(ROOT)
        cls.original = cls.snapshot.sources[ROOT / g.BRIDGE].decode()
        cls.source = g.annotated(cls.original)
        cls.model = bridge.translation.MODEL.read_text()
        cls.policy = bridge.policy(cls.snapshot)

    def test_only_adds_reviewed_postconditions(self):
        bridge.check_program(self.original, self.source)
        self.assertEqual(self.source.count("ensures(") - self.original.count("ensures("), 273)
        self.assertEqual(self.policy["units"], {
            "move_asset_if_needed": 3, "spend_outbound": 7, "settle_inbound": 7,
            "hajimari": 10, g.ROTATE: 19, g.ENABLE: 38, g.REGISTER: 29, g.BIND: 84,
            g.OPEN: 54, g.GOVERN: 54, g.PAUSE: 42, g.RESUME: 42, g.FREEZE: 44,
            g.LIFT: 22, g.SEND: 37, g.RECEIVE: 33,
        })
        self.assertEqual(sum(self.policy["units"].values()), 525)
        for before, after in (
            ("BridgeProofAuthority = proof_authority;", "BridgeProofAuthority = guardian;"),
            ("OutboundSender[transfer] = sender;", "OutboundSender[transfer] = BridgeOwner;"),
            ("ConsumedInbound[message_id] = 1;", "ConsumedInbound[message_id] = 0;"),
            (f"ensures({g.INITIAL['reserve']})", ""),
            (f"ensures({g.additions(g.SEND)['issuer']})", ""),
            ("amount <= old(AssetLockedTotal", "amount >= old(AssetLockedTotal"),
        ):
            with self.subTest(change=before):
                self.assertIn(before, self.source)
                changed = self.source.replace(before, after, 1)
                # Even if generated reproducibly, a program or claim change needs review.
                with patch.object(g, "annotated", return_value=changed), self.assertRaises(ValueError):
                    bridge.check_program(self.original, changed)

    def test_public_authority_inventory(self):
        for before, after in (
            ("view fn main()", "kotoage fn main()"),
            ("authorize(Admin)", "authorize(Entry)"),
            ("authorize(Entry)", "authorize(AssetOps)"),
            ("authorize(AssetOps)", "authorize(Entry)"),
        ):
            with self.subTest(change=before):
                changed = self.original.replace(before, after, 1)
                with self.assertRaisesRegex(ValueError, "authority and method inventory"):
                    bridge.check_program(changed, g.annotated(changed))

    def test_translation_rejects_changed_arguments_types_and_claims(self):
        bridge.translation.check(self.source, self.model)
        for name, before, after in (
            ("hajimari", "BridgeOwner == context::authority()", "BridgeOwner == guardian"),
            ("hajimari", "forall(Name idx:", "forall(AssetDefinitionId idx:"),
            ("hajimari", "NextOutboundNonce.get(idx).unwrap_or(1)", "NextOutboundNonce.get(idx).unwrap_or(0)"),
            (g.ROTATE, "BridgeProofAuthority == proof_authority", "BridgeProofAuthority == BridgeOwner"),
            (g.REGISTER, "who == context::authority()", "who == TreasuryAccount"),
            (g.BIND, "== vault_account", "== TreasuryAccount"),
            (g.OPEN, "RouteAssetKey.get(route).unwrap_or(route)", "RouteAssetKey.get(route).unwrap_or(asset_key)"),
            (g.GOVERN, "context::authority() == BridgeProofAuthority", "context::authority() == BridgeOwner"),
            (g.GOVERN, "== message_id", "== route"),
            (g.FREEZE, "context::authority() == BridgeGuardian", "context::authority() == BridgeOwner"),
            (g.SEND, f"ensures({g.COMMON['sent']})", ""),
            (g.SEND, g.additions(g.SEND)["issuer"], g.additions(g.SEND)["issuer"].replace(g.AUTH, "BridgeOwner")),
            (g.SEND, "== recipient", "== transfer"),
            (g.SEND, "who == context::authority()", "who == BridgeOwner"),
            (g.SEND, "idx != RouteAssetKey.get(route)", "idx == RouteAssetKey.get(route)"),
            (g.RECEIVE, "old(BridgeProofAuthority)", "BridgeProofAuthority"),
            (g.RECEIVE, "idx != message_id", "idx == message_id"),
            (g.RECEIVE, "who == recipient", "who == context::authority()"),
            (g.RECEIVE, "recipient != RouteVaultAccount", "recipient == RouteVaultAccount"),
            (g.RECEIVE, "amount <= old(AssetLockedTotal", "amount >= old(AssetLockedTotal"),
            (g.RECEIVE, "old(ledger::asset::total_supply(asset_definition: coin)) +",
             "old(ledger::asset::total_supply(asset_definition: coin)) -"),
        ):
            with self.subTest(method=name, change=before):
                marker = "    hajimari(" if name == "hajimari" else f"    kotoage fn {name}("
                start, rest = self.source.split(marker, 1)
                self.assertIn(before, rest.split("{", 1)[0])
                with self.assertRaises(ValueError):
                    bridge.translation.check(start + marker + rest.replace(before, after, 1), self.model)
        with self.assertRaises(ValueError):
            bridge.translation.check(self.source, self.model.replace("t.sender (transfer)", "s.sender (transfer)"))

    def units(self):
        # Recreate source locations, repeated exits and assertions from inlined helpers.
        units = {}
        for (line, col), clause in bridge.proof_clauses.annotations(self.source).items():
            name = clause.owner
            kind = "hajimari" if name == "hajimari" else "kotoage" if name in bridge.EXITS else "fn"
            unit = units.setdefault(name, {"name": name, "kind": kind, "obligations": []})
            unit["obligations"].append({
                "title": " ".join(clause.body), "kind": clause.kind, "status": "proved",
                "location": {"file": str(g.BRIDGE), "line": line, "column": col}})
        for name, count in bridge.EXITS.items():
            units[name]["obligations"] *= count
        for name in ("spend_outbound", "settle_inbound", g.REGISTER):
            units[name]["obligations"].extend(units["move_asset_if_needed"]["obligations"])
        for name, helper in ((g.SEND, "spend_outbound"), (g.RECEIVE, "settle_inbound")):
            units[name]["obligations"].extend(units[helper]["obligations"])
        return units

    def test_requires_initializer_and_every_public_exit_in_order(self):
        units = self.units()
        self.assertEqual({k: len(v["obligations"]) for k, v in units.items()}, self.policy["units"])

        def check():
            bridge.check_coverage(self.source, list(units.values()), self.policy["effects"])

        check()
        for name, count in {"hajimari": 1, **bridge.EXITS}.items():
            rows = units[name]["obligations"]
            size = sum(row["kind"] == "ensures" for row in rows) // count
            for changed in (rows[size:], [rows[1], rows[0], *rows[2:]], rows + rows[:size]):
                with self.subTest(method=name, size=len(changed)), patch.dict(units[name], obligations=changed):
                    with self.assertRaises(ValueError):
                        check()
            with patch.dict(rows[0], status="unknown"), self.assertRaises(ValueError):
                check()
        with patch.dict(units["hajimari"], kind="kotoage"), self.assertRaisesRegex(ValueError, "initializer"):
            check()
        with patch.dict(units[g.SEND]["obligations"][0], units[g.RECEIVE]["obligations"][0]):
            with self.assertRaisesRegex(ValueError, "unmatched"):
                check()

    def test_report_binds_live_source_images_and_queued_assumptions(self):
        # Synthetic IDs and certificate summaries isolate report validation from Lean replay.
        proofs = bridge.proofs
        source = self.source.encode()
        units = list(self.units().values())
        expected = dict(self.policy)
        titles, _ = proofs.comparison_inventory(source)
        methods = sorted(proofs.public_functions(source))
        units += [{"name": name, "kind": "bytecode",
                   "obligations": [{"title": t, "kind": "bytecode", "status": "proved"} for t in titles]}
                  for name in methods]
        for i, unit in enumerate(units):
            unit["obligations"] = [dict(row, id=f"{i}/{j}", certificate={"digest": "a" * 64, "nodes": 1})
                                   for j, row in enumerate(unit["obligations"])]
        expected["specification_sha256"] = proofs.specification_hash([u for u in units if u["kind"] != "bytecode"])
        assumptions = [*proofs.QUEUED_ASSUMPTIONS,
                       "the bytecode comparison covers executions that do not run out of gas, memory, "
                       "stack or state size, and assumes that every durable scalar exists at the entries "
                       "other than `hajimari`"]
        compiled = proofs.Images({g.CONTRACT: {"path": "artifacts/compiled/bridge/sccp_bridge.to",
                                              "artifact_hex": "abcd"}}, {g.CONTRACT: []})
        subject = {"name": expected["seiyaku"], "source": str(g.BRIDGE), "kind": "seiyaku",
                   "source_hash": proofs.source_hash(source), "artifact_hex": "abcd", "imports": []}
        report = {
            "schema": "iroha.proof_report.v1", "assumptions": assumptions, "subject": subject, "units": units,
            "checkers": [{"name": "kotodama-kernel", "status": "checked"},
                         {"name": "lean", "status": "checked", "version": "test"},
                         {"name": "ivm-bytecode", "status": "checked",
                          "functions": dict(total=len(methods), validated=len(methods))}],
            "totals": dict(proved=sum(len(u["obligations"]) for u in units), unknown=0, refuted=0, unsupported=0),
        }
        digests = {"source": bridge.OBLIGATIONS, "bytecode": expected["bytecode_obligations_sha256"]}

        def check():
            bridge.check_result(report, ROOT, "test", self.source, expected, compiled)

        with patch.object(proofs, "check_exports", return_value=digests), patch.object(
                proofs.Images, "verify", autospec=True, side_effect=lambda img, subjects, _: img.projection(subjects)):
            check()
            for obj, changes in (
                (subject, {"source_hash": proofs.source_hash(self.original.encode())}),
                (subject, {"artifact_hex": "1234"}),
                (subject, {"imports": [compiled.files[g.CONTRACT]]}),
                (report, {"assumptions": assumptions[:-1]}),
                (report, {"assumptions": assumptions + ["imported guarantee"]}),
                (report, {"assumptions": [*assumptions[:-1], assumptions[-1] + " except receive"]}),
                (digests, {"source": "0" * 64}),
                (digests, {"bytecode": "0" * 64}),
                (units[-1], {"obligations": units[-1]["obligations"][:-1]}),
            ):
                with self.subTest(field=list(changes)), patch.dict(obj, changes), self.assertRaises(ValueError):
                    check()

    def test_staging_and_in_run_artifact_change(self):
        def run(command, *, cwd, check):
            self.assertTrue(check)
            self.assertEqual(command[command.index("--source-root") + 1], cwd)
            self.assertEqual((cwd / g.BRIDGE).read_bytes(), self.source.encode())
            self.assertNotIn("--callee", command)
            for option in ("--queued-ledger", "--lean", "--emit-lean"):
                self.assertIn(option, command)
            for flag in ("--bytecode", "--include-artifacts"):
                self.assertEqual(flag in command, bytecode)
            command[command.index("--report") + 1].write_text("{}")

        with patch.object(bridge.subprocess, "run", run), patch.object(bridge, "check_result") as checked:
            bytecode = False
            bridge.verify(Path("koto"), ROOT / "formal", bytecode)
            self.assertEqual(checked.call_args.args[3:], (self.source, self.policy, None))
            bytecode = True
            before, after = object(), object()
            with patch.object(bridge, "images", side_effect=[before, after]):
                with self.assertRaisesRegex(ValueError, "compiled bridge changed"):
                    bridge.verify(Path("koto"), ROOT / "formal", bytecode)
            self.assertEqual(checked.call_args.args[3:], (self.source, self.policy, before))


if __name__ == "__main__":
    unittest.main()
