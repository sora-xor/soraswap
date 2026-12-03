# SPDX-License-Identifier: Apache-2.0
import json
import os
from pathlib import Path
import subprocess
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[1]


class LaunchpadTokenDomainTests(unittest.TestCase):
    def run_domain(self, owner="", transfer_status=0, readback="factory-subject"):
        with tempfile.TemporaryDirectory() as directory:
            owner_file = Path(directory) / "owner"
            owner_file.write_text(owner)
            calls = Path(directory) / "calls"
            calls.touch()
            result = subprocess.run(["zsh", "-c", '''
source "$REAL_ROOT/scripts/common.sh"
SORASWAP_AUTHORITY=authority
contract_subject_account_for_literal() {
  [[ "$*" == 'selected.toml exact-factory-address' ]] || return 80
  print factory-subject
}
iroha_cli_json() {
  [[ "$*" == '--config selected.toml ledger domain get --id '* ]] || return 81
  local owner="$(cat "$OWNER_FILE")"
  [[ -n "$owner" ]] || return 1
  jq -cn --arg id "$7" --arg owner "$owner" '{id:$id,owned_by:$owner}'
}
ensure_domain_sns_lease() {
  print -r -- "acquire:$*" >> "$CALLS"
  print authority > "$OWNER_FILE"
}
iroha_cli_with_authority_fee() {
  print -r -- "transfer:$*" >> "$CALLS"
  [[ "$*" == 'selected.toml ledger domain transfer --id '* && "$7" == --from && "$8" == authority && "$9" == --to && "${argv[10]}" == factory-subject ]] || return 82
  print -r -- "$READBACK" > "$OWNER_FILE"
  return "$TRANSFER_STATUS"
}
ensure_launchpad_token_issuance_domain selected.toml exact-factory-address
'''], cwd=ROOT, text=True, capture_output=True, env={**os.environ,
                "REAL_ROOT": str(ROOT), "OWNER_FILE": str(owner_file), "CALLS": str(calls),
                "TRANSFER_STATUS": str(transfer_status), "READBACK": readback})
            return result, calls.read_text().splitlines()

    def test_new_factory_gets_a_dedicated_owned_domain(self):
        result, calls = self.run_domain()
        self.assertEqual(result.returncode, 0, result.stderr)
        domain = result.stdout.strip()
        self.assertRegex(domain, r"^launchpad-[0-9a-f]{24}\.universal$")
        self.assertEqual(len(calls), 2)
        self.assertEqual(calls[0], f"acquire:selected.toml {domain[:-10]}")
        self.assertIn(f"--id {domain} --from authority --to factory-subject", calls[1])

    def test_exact_current_factory_ownership_is_idempotent(self):
        result, calls = self.run_domain(owner="factory-subject")
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertEqual(calls, [])

    def test_foreign_owner_is_never_recovered_or_transferred(self):
        result, calls = self.run_domain(owner="old-factory-subject")
        self.assertNotEqual(result.returncode, 0)
        self.assertEqual(calls, [])

    def test_transfer_failure_or_wrong_readback_is_rejected(self):
        for kwargs in [{"transfer_status": 7}, {"readback": "authority"}]:
            with self.subTest(kwargs=kwargs):
                result, calls = self.run_domain(owner="authority", **kwargs)
                self.assertNotEqual(result.returncode, 0)
                self.assertEqual(len(calls), 1)

    def test_redeployment_uses_a_distinct_domain(self):
        result = subprocess.run(["zsh", "-c", '''
source "$REAL_ROOT/scripts/common.sh"
launchpad_token_issuance_domain exact-factory-address
launchpad_token_issuance_domain next-factory-address
launchpad_token_issuance_domain exact-factory-address
'''], cwd=ROOT, text=True, capture_output=True, env={**os.environ,"REAL_ROOT":str(ROOT)})
        self.assertEqual(result.returncode, 0, result.stderr)
        first, second, third = result.stdout.splitlines()
        self.assertEqual(first, third)
        self.assertNotEqual(first, second)


if __name__ == "__main__":
    unittest.main()
