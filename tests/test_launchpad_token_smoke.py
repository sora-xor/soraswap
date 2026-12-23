# SPDX-License-Identifier: Apache-2.0
import json
import os
from pathlib import Path
import subprocess
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[1]
ASSET = "6pEP9RjNoZ7beWkT3pLfKoM1dyfi"


class LaunchpadTokenSmokeTests(unittest.TestCase):
    def smoke(self, *, owner="factory-subject", home="issuance.universal", supply="150", held="125", surplus="25",
              state=None, height=50):
        with tempfile.TemporaryDirectory() as directory:
            directory = Path(directory)
            payload = directory / "payload.json"
            native = directory / "native"
            native.write_text('''#!/bin/zsh
set -eu
[[ "$*" == 'asset-id --config selected.toml --domain issuance.universal --name token_smoke_run_1' ]]
print '"6pEP9RjNoZ7beWkT3pLfKoM1dyfi"'
''')
            native.chmod(0o700)
            result = subprocess.run(["zsh", "-c", '''
source "$REAL_ROOT/scripts/common.sh"
SORASWAP_AUTHORITY=authority
SORASWAP_SMOKE_GAS_LIMIT=10000
ensure_launchpad_token_issuance_domain() {
  [[ "$*" == 'selected.toml factory-address' ]] || return 80
  print issuance.universal
}
contract_subject_account_for_literal() { print factory-subject; }
ensure_soraswap_contract_deploy_bin() { SORASWAP_ACTIVE_CONTRACT_DEPLOY_BIN="$NATIVE_BIN"; }
soraswap_current_block_height() { print -r -- "$HEIGHT"; }
call_contract_and_wait() {
  [[ "$1 $2 $3" == 'selected.toml factory-address create_token_sale' ]] || return 81
  print -r -- "$4" > "$PAYLOAD_FILE"
  print transaction-hash
}
submit_contract_view() {
  [[ "$1 $2 $3" == 'selected.toml factory-address sale_token_state' ]] || return 82
  jq -cn --argjson state "$STATE" '{ok:true,normalized_result:$state}'
}
iroha_cli_json() {
  [[ "$*" == '--config selected.toml ledger asset definition get --id 6pEP9RjNoZ7beWkT3pLfKoM1dyfi' ]] || return 83
  print -r -- "$DEFINITION"
}
asset_value_for_account_id() {
  case "$3" in factory-subject) print -r -- "$HELD" ;; authority) print -r -- "$SURPLUS" ;; *) return 84 ;; esac
}
smoke_launchpad_token_creation selected.toml factory-address payment-asset run_1
'''], cwd=ROOT, text=True, capture_output=True, env={**os.environ,
                "REAL_ROOT": str(ROOT), "NATIVE_BIN": str(native), "PAYLOAD_FILE": str(payload), "HEIGHT": str(height),
                "HELD": held, "SURPLUS": surplus, "STATE": json.dumps(state or [1,150,100,25]),
                "DEFINITION": json.dumps({"id":ASSET,"owning_domain":home,"owned_by":owner,
                    "balance_scope_policy":"Global","total_quantity":supply})})
            return result, json.loads(payload.read_text()) if payload.exists() else None

    def test_current_creation_checks_native_supply_home_and_reserved_inventory(self):
        result, payload = self.smoke()
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertEqual(payload, {"sale":"token_smoke_run_1","owning_domain":"issuance.universal",
            "sale_asset":ASSET,"payment_asset":"payment-asset","treasury":"authority",
            "initial_supply":"150","claim_inventory":"100","seed_inventory":"25",
            "unit_price":"1","soft_cap":"1","hard_cap":"100",
            "claim_start_slot":"1050","claim_end_slot":"2050"})
        evidence = json.loads(result.stdout)
        self.assertEqual(evidence["transaction_hash"], "transaction-hash")
        self.assertEqual(evidence["factory_balance"], "125")
        self.assertEqual(evidence["surplus_balance"], "25")

    def test_creation_requires_a_committed_height_and_reachable_claim_window(self):
        maximum = 2**64 - 1
        result, payload = self.smoke(height=maximum - 2000)
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertEqual(payload["claim_start_slot"], str(maximum - 1000))
        self.assertEqual(payload["claim_end_slot"], str(maximum))
        for height in (0, maximum - 1999):
            with self.subTest(height=height):
                result, payload = self.smoke(height=height)
                self.assertNotEqual(result.returncode, 0)
                self.assertIsNone(payload)

    def test_incorrect_owner_home_supply_or_reserves_fails(self):
        for kwargs in [{"owner":"foreign"},{"home":"foreign.universal"},{"supply":"151"},
                       {"held":"124"},{"surplus":"26"},{"state":[1,150,99,25]}]:
            with self.subTest(kwargs=kwargs):
                result, _ = self.smoke(**kwargs)
                self.assertNotEqual(result.returncode, 0)


if __name__ == "__main__":
    unittest.main()
