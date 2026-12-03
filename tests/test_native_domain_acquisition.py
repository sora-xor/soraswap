"""SNS acquisitions use one current native plan and never a registration fallback."""

import json
import os
from pathlib import Path
import subprocess
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[1]


class NativeDomainAcquisitionTests(unittest.TestCase):
    def acquire(self, *, instructions=None, apply_status=0, owner="authority"):
        if instructions is None:
            instructions = [{"wire_id": "iroha.alias.ensure", "framed_payload": [1]}]
        with tempfile.TemporaryDirectory() as tmp:
            directory = Path(tmp)
            calls = directory / "calls.txt"
            calls.touch()
            native = directory / "native"
            native.write_text('''#!/bin/zsh
set -eu
[[ "$1" == domain-intent && "$2" == --config && "$3" == selected.toml
   && "$4" == --domain && "$5" == batch-amm.universal && "$6" == --policy ]]
jq -e '.suffix_id == 4098 and .policy_version == 3' "$7" >/dev/null
print -r -- '{"schema_version":1,"intents":[]}'
''')
            native.chmod(0o700)
            result = subprocess.run(["zsh", "-c", '''
source "$REAL_ROOT/scripts/common.sh"
SORASWAP_ROOT="$RUN_ROOT"
SORASWAP_AUTHORITY=authority
ensure_soraswap_contract_deploy_bin() { SORASWAP_ACTIVE_CONTRACT_DEPLOY_BIN="$NATIVE_BIN"; }
iroha_cli_json() {
  print -r -- "$*" >> "$CALLS"
  if [[ "$*" == '--config selected.toml app sns policy --suffix-id 4098' ]]; then
    print '{"suffix_id":4098,"policy_version":3}'
  elif [[ "$*" == '--config selected.toml app alias setup plan '* ]]; then
    [[ "$7" == --intent-file && "$9" == --plan-file ]] || return 90
    jq -e '.schema_version == 1' "$8" >/dev/null || return 91
    print -r -- "$PLAN" > "${argv[10]}"
    print -r -- "$PLAN"
  elif [[ "$*" == '--config selected.toml ledger domain get --id batch-amm.universal' ]]; then
    jq -cn --arg owner "$OWNER" '{id:"batch-amm.universal",owned_by:$owner}'
  else
    return 92
  fi
}
iroha_cli_with_authority_fee() {
  print -r -- "$*" >> "$CALLS"
  [[ "$*" == 'selected.toml app alias setup apply --plan-file '* ]] || return 93
  print '{"status":"Applied"}'
  return "$APPLY_STATUS"
}
ensure_domain_sns_lease selected.toml batch-amm
'''], cwd=ROOT, text=True, capture_output=True, env={**os.environ,
                "SORASWAP_ROOT": str(ROOT), "REAL_ROOT": str(ROOT), "RUN_ROOT": str(directory),
                "NATIVE_BIN": str(native), "CALLS": str(calls), "OWNER": owner,
                "PLAN": json.dumps({"body": {"instructions": instructions}}),
                "APPLY_STATUS": str(apply_status)})
            return result, calls.read_text().splitlines()

    def test_applies_verified_plan_once_and_checks_owned_domain(self):
        result, calls = self.acquire()
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertEqual(sum("app alias setup apply" in call for call in calls), 1)
        self.assertTrue(calls[-1].endswith("ledger domain get --id batch-amm.universal"))
        self.assertTrue(all("app sns register" not in call for call in calls))

    def test_native_noop_plan_does_not_submit(self):
        result, calls = self.acquire(instructions=[])
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertTrue(all("app alias setup apply" not in call for call in calls))

    def test_failed_apply_never_uses_existing_state_as_success(self):
        result, calls = self.acquire(apply_status=7)
        self.assertNotEqual(result.returncode, 0)
        self.assertEqual(sum("app alias setup apply" in call for call in calls), 1)
        self.assertTrue(all("ledger domain get" not in call for call in calls))

    def test_malformed_plan_or_foreign_owner_is_rejected(self):
        for kwargs in [{"instructions": "invalid"}, {"owner": "foreign"}]:
            with self.subTest(kwargs=kwargs):
                result, _ = self.acquire(**kwargs)
                self.assertNotEqual(result.returncode, 0)


if __name__ == "__main__":
    unittest.main()
