"""Offline checks of fixed-point funding decisions and exact CLI arguments."""
import os
from pathlib import Path
import subprocess
import unittest


ROOT = Path(__file__).resolve().parents[1]
TICK = "0." + "0" * 27 + "1"
MAX = 2**511 - 1


class AssetShortfall(unittest.TestCase):
    def invoke(self, command, *args):
        # The real transfer helper discards stdout. Record every CLI call on fd 3.
        harness = """
        source "$SORASWAP_ROOT/scripts/common.sh"
        exec 3>&1
        SORASWAP_AUTHORITY=operator
        asset_definition_id_for_alias() { [[ "$definition" != error ]] && print -r -- "$definition"; }
        asset_value_for_account_id() { print -r -- "$observed"; }
        asset_value_for_account() { print -r -- "$observed"; }
        is_generated_local_client() { return 0; }
        iroha_cli_with_authority_fee() { print -ru3 -- "CLI $*"; }
        """
        env = {k: v for k, v in os.environ.items() if not k.startswith(("TORII_", "SORASWAP_"))}
        env["SORASWAP_ROOT"] = str(ROOT)
        if "SORASWAP_IROHA_ROOT" in os.environ:
            env["SORASWAP_IROHA_ROOT"] = os.environ["SORASWAP_IROHA_ROOT"]
        return subprocess.run(["zsh", "-f", "-c", harness + command, "offline", *args],
                              env=env, text=True, capture_output=True)

    def fund(self, target, current, *, alias="reward#soraswap", asset="reward", mode="local"):
        return self.invoke("""
            definition="$1"
            [[ "$definition" != base ]] || definition="$SORASWAP_XOR_ASSET_DEFINITION_ID"
            observed="$2"
            ensure_asset_balance_min client "$3" treasury "$4" "$5"
        """, asset, current, alias, target, mode)

    def test_exact_mint(self):
        for target, current, expected in [
            ("10000000000000000000", "1", "9999999999999999999"),
            ("1000000", TICK, "999999." + "9" * 28),
            ("1.0000000000000000000000000001", "1", TICK),
            (str(MAX), "0", str(MAX)),
        ]:
            with self.subTest(target=target):
                result = self.fund(target, current)
                self.assertEqual(result.returncode, 0, result.stderr)
                self.assertEqual(result.stdout.splitlines()[-1],
                                 f"CLI client ledger asset mint --definition reward --account treasury --quantity {expected}")

    def test_sufficient_balance_is_a_noop(self):
        for current in ("1000", "1000.1"):
            result = self.fund("1000", current)
            self.assertEqual(result.returncode, 0, result.stderr)
            self.assertNotIn("CLI", result.stdout)

    def test_invalid_quantities_cannot_reach_the_ledger(self):
        for target, current in [
            ("-1", "0"), ("1", "-1"), ("NaN", "0"), ("1", "Infinity"),
            ("1e-29", "0"), ("1e999999999", "0"), ("1", "malformed"),
            (str(MAX + 1), "0"), (str(MAX), TICK),
        ]:
            with self.subTest(target=target, current=current):
                result = self.fund(target, current)
                self.assertNotEqual(result.returncode, 0)
                self.assertNotIn("CLI", result.stdout)

    def test_base_asset_never_minted(self):
        for alias, asset in [("reward#soraswap", "base"), ("xor#universal", "base"),
                             ("xor#universal", ""), ("xor#universal", "other")]:
            result = self.fund("10", "1", alias=alias, asset=asset, mode="testnet")
            self.assertNotEqual(result.returncode, 0)
            self.assertNotIn("CLI", result.stdout)

    def test_unresolved_helper_never_minted(self):
        for asset in ("", "error"):
            result = self.fund("10", "1", asset=asset)
            self.assertNotEqual(result.returncode, 0)
            self.assertNotIn("CLI", result.stdout)

    def test_transfer_quantity(self):
        command = 'transfer_asset_balance_between_accounts client sender recipient asset "$1"'
        result = self.invoke(command, TICK)
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertEqual(result.stdout.strip(), "CLI client ledger asset transfer --definition asset "
                         f"--account sender --to recipient --quantity {TICK}")
        for amount in ("0", "-1", "1e-29"):
            result = self.invoke(command, amount)
            self.assertEqual(result.returncode == 0, amount == "0")
            self.assertNotIn("CLI", result.stdout)

    def test_oracle_top_up_checks_both_balances(self):
        command = """
            SORASWAP_ACTIVE_ORACLE_ACCOUNT=oracle
            observed="$1"
            after="$2"
            soraswap_prepare_oracle_client_config() { return 0; }
            ensure_account_registered() { return 0; }
            public_env_for_config() { return 1; }
            fee_asset_definition_id_for_config() { print -r -- fee; }
            authority_from_config() { print -r -- operator; }
            iroha_cli_with_authority_fee() { print -ru3 -- "CLI $*"; observed="$after"; }
            soraswap_ensure_oracle_account_ready client
        """
        for before, after, success, transferred in [
            ("1001", "1001", True, False), ("Infinity", "1000", False, False),
            (TICK, "1000", True, True), (TICK, "999", False, True), (TICK, "Infinity", False, True),
        ]:
            with self.subTest(before=before, after=after):
                result = self.invoke(command, before, after)
                self.assertEqual(result.returncode == 0, success, result.stderr)
                expected = ("CLI client ledger asset transfer --definition fee --account operator "
                            "--to oracle --quantity 999." + "9" * 28) if transferred else ""
                self.assertEqual(result.stdout.strip(), expected)
