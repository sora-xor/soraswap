# SPDX-License-Identifier: Apache-2.0
"""Mutate browser profile selection and forwarding in memory only."""
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "scripts"))
import check_profile_routes as proof


CONSOLE = proof.CONSOLE.read_text()
TRADER = proof.TRADER.read_text()
LOOKUP = "self.resolve_proxy_environment(environment)"
READS = ("handle_torii_read_proxy", "handle_pipeline_transaction_status")


class ProfileRoutes(unittest.TestCase):
    def test_current_sources(self):
        proof.check(CONSOLE, TRADER)

    def reject(self, trader, method, before, after):
        source = TRADER if trader else CONSOLE
        start = source.index(f"    def {method}(")
        stop = source.find("\n    def ", start + 1)
        if stop < 0:
            stop = len(source)
        block = source[start:stop]
        self.assertIn(before, block)
        changed = source[:start] + block.replace(before, after, 1) + source[stop:]
        console, ui = (CONSOLE, changed) if trader else (changed, TRADER)
        with self.assertRaises(ValueError):
            proof.check(console, ui)

    def test_read_handlers_require_the_resolved_profile(self):
        for trader in (False, True):
            extra = "handle_chain_height" if trader else "handle_transactions_history"
            for method in (*READS, extra):
                for before, after in (
                    (LOOKUP, "({}, self.state.signers.get(environment), 'unreviewed')"),
                    ("signer=signer,", "signer=None,"),
                    ("torii_url=torii_url,", "torii_url=signer.torii_url,"),
                    ("environment=environment,", "environment='other',"),
                ):
                    with self.subTest(trader=trader, method=method, change=after):
                        self.reject(trader, method, before, after)

    def test_get_selection_and_control_flow(self):
        for trader in (False, True):
            for before, after in (
                ('query_params.pop("environment"', 'query_params.pop("profile"'),
                ("parse_bounded_query(parsed.query)", "parse_bounded_query('environment=other')"),
                (LOOKUP, LOOKUP + "\n            signer = self.state.signers[environment]"),
                ("payload = self.execute_upstream_request(", "payload = other.execute_upstream_request("),
                ("except KeyError as exc:", "except KeyError:\n            pass\n        except LookupError as exc:"),
            ):
                with self.subTest(trader=trader, change=after):
                    self.reject(trader, "handle_torii_read_proxy", before, after)

    def test_trader_batch_keeps_selected_signer(self):
        for before, after in (
            ('environment = body.get("environment", "")', 'environment = "other"'),
            (LOOKUP, "self.resolve_proxy_environment('other')"),
            (LOOKUP, "({}, self.state.signers[environment], 'other')"),
            ("env_record, signer, torii_url =", "env_record, torii_url, signer ="),
            ("signer=signer,", "signer=self.state.signers[environment],"),
            ("torii_url=torii_url,", "torii_url='other',"),
        ):
            with self.subTest(change=after):
                self.reject(True, "do_POST", before, after)

    def test_bridge_lookup_and_each_inspection(self):
        for method, before, after in (
            ("resolve_contract", "self.resolve_environment(environment)", "self.resolve_environment('other')"),
            ("resolve_contract", "return env_record, contract, signer",
             "return env_record, contract, self.signers[environment]"),
            ("handle_bridge_inspect", "self.state.resolve_contract(environment, BRIDGE_CONTRACT_KEY)",
             "self.state.resolve_contract('other', BRIDGE_CONTRACT_KEY)"),
            ("handle_bridge_inspect", 'normalize_torii_url(env_record.get("torii_url"))', "signer.torii_url"),
            ("handle_bridge_inspect", "for entrypoint, payload in inspections:",
             "for entrypoint, payload in inspections:\n            signer = self.state.signers[environment]"),
            ("handle_bridge_inspect", "for entrypoint, payload in inspections:",
             "for entrypoint, payload in inspections[:1]:"),
            ("handle_bridge_inspect", "signer=signer,", "signer=self.state.signers[environment],"),
        ):
            with self.subTest(method=method, change=after):
                self.reject(False, method, before, after)

    def test_unreviewed_dispatch_is_rejected(self):
        for trader in (False, True):
            for dispatch in ("self.execute_upstream_request()", "proxy_torii_request()"):
                with self.subTest(trader=trader, dispatch=dispatch):
                    self.reject(trader, "do_GET", "parsed = urllib.parse.urlparse(self.path)",
                                dispatch + "\n        parsed = urllib.parse.urlparse(self.path)")


if __name__ == "__main__":
    unittest.main()
