"""Deployment namespace bootstrap uses current, bounded alias permissions."""

import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest


ROOT = Path(__file__).resolve().parents[1]


def domain_permission(domain):
    return {"name": "CanManageAccountAlias", "payload": {
        "scope": {"scope": "domain", "value": domain}}}


def exact_permission(name):
    return {"name": "CanManageAccountAlias", "payload": {
        "scope": {"scope": "alias", "value": {
            "canonical_name": {"label": name, "domain": "dlmm", "dataspace": "universal"},
            "dataspace_id": 0}}}}


class ContractNamespaceBootstrapTests(unittest.TestCase):
    def readiness(self, permissions):
        result = subprocess.run(["zsh", "-c", '''
source "$SORASWAP_ROOT/scripts/common.sh"
SORASWAP_AUTHORITY=authority
public_env_for_config() { return 0; }
asset_definition_alias_exists() { return 0; }
iroha_cli_json() {
  if [[ "$*" == *' account permission list --id authority --all' ]]; then
    jq -cn --argjson items "$PERMISSIONS" '{items:$items,next_cursor:null}'
  else
    print '{}'
  fi
}
list_contracts() {
  print -r -- "$SORASWAP_ROOT/contracts/dlmm/dlmm_pool.ko"
  print -r -- "$SORASWAP_ROOT/contracts/dlmm/dlmm_router.ko"
}
if public_helper_asset_bootstrap_needed selected.toml; then
  print needed
else
  print ready
fi
'''], cwd=ROOT, text=True, capture_output=True,
            env={**os.environ, "SORASWAP_ROOT": str(ROOT), "PERMISSIONS": json.dumps(permissions)})
        self.assertEqual(result.returncode, 0, result.stderr)
        return result.stdout.strip()

    def test_existing_assets_still_require_alias_permission(self):
        self.assertEqual(self.readiness([]), "needed")
        self.assertEqual(self.readiness([exact_permission("dlmm_pool")]), "needed")

    def test_exact_aliases_or_matching_domain_satisfy_preflight(self):
        self.assertEqual(self.readiness([domain_permission("dlmm.universal")]), "ready")
        self.assertEqual(self.readiness([
            exact_permission("dlmm_pool"), exact_permission("dlmm_router")]), "ready")

    def test_other_domain_and_dataspace_grants_do_not_cover_domain_aliases(self):
        for permission in [domain_permission("soraswap.universal"), {
            "name": "CanManageAccountAlias", "payload": {"scope": {"scope": "dataspace", "value": 0}}}]:
            with self.subTest(permission=permission):
                self.assertEqual(self.readiness([permission]), "needed")

    def bootstrap(self, foreign_namespace=""):
        with tempfile.TemporaryDirectory() as tmp:
            directory = Path(tmp)
            shutil.copyfile(ROOT / "scripts/bootstrap_assets.sh", directory / "bootstrap_assets.sh")
            grants = directory / "grants.jsonl"
            grants.touch()
            (directory / "common.sh").write_text('''
source "$SORASWAP_ROOT/scripts/common.sh"
SORASWAP_AUTHORITY=authority
client_config_or_default() { print selected.toml; }
ensure_client() { :; }
ensure_authority() { :; }
treasury_account_for_mode() { print authority; }
public_env_for_config() { return 1; }
ensure_domain_sns_lease() { :; }
ensure_account_registered() { :; }
ensure_asset_definition_alias() { :; }
require_asset_definition_alias() { :; }
ensure_asset_balance_min() { :; }
account_has_exact_permission_json() {
  jq -se --argjson expected "$3" 'any(.[]; . == $expected)' "$GRANTS" >/dev/null
}
soraswap_production_operator_permission_grant_forbidden() { return 1; }
ensure_exact_account_permission_json() { print -r -- "$3" >> "$GRANTS"; }
iroha_cli_json() {
  [[ "$*" == *' ledger domain get --id '* ]] || return 90
  local namespace="${argv[-1]}" owner=authority
  [[ "$namespace" != "$FOREIGN_NAMESPACE" ]] || owner=foreign
  jq -cn --arg id "$namespace" --arg owner "$owner" '{id:$id,owned_by:$owner}'
}
''')
            result = subprocess.run(["zsh", str(directory / "bootstrap_assets.sh"), "local"],
                cwd=ROOT, text=True, capture_output=True, env={**os.environ,
                    "SORASWAP_ROOT": str(ROOT), "SORASWAP_DEPLOY_SCOPE": "foundation",
                    "GRANTS": str(grants), "FOREIGN_NAMESPACE": foreign_namespace})
            return result, [json.loads(line) for line in grants.read_text().splitlines()]

    def test_foundation_bootstrap_grants_only_its_owned_namespaces(self):
        result, grants = self.bootstrap()
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertCountEqual(grants, [domain_permission(domain + ".universal") for domain in
            ["n3x", "dlmm", "batch-amm", "launchpad", "escrow"]])

    def test_foreign_namespace_requires_preprovisioned_permission(self):
        result, grants = self.bootstrap("dlmm.universal")
        self.assertNotEqual(result.returncode, 0)
        self.assertIn("is not owned by the configured authority", result.stderr)
        self.assertNotIn(domain_permission("dlmm.universal"), grants)

    def provision(self, alias, *, permissions=None, production=False):
        return subprocess.run(["zsh", "-c", '''
source "$SORASWAP_ROOT/scripts/common.sh"
SORASWAP_AUTHORITY=authority
account_has_exact_permission_json() {
  jq -e --argjson expected "$3" 'any(.[]; . == $expected)' <<<"$PERMISSIONS" >/dev/null
}
soraswap_production_operator_permission_grant_forbidden() { [[ "$PRODUCTION" == 1 ]]; }
ensure_domain_sns_lease() { print -r -- "SNS:$2"; }
iroha_cli_json() {
  jq -cn --arg id "${argv[-1]}" '{id:$id,owned_by:"authority"}'
}
ensure_exact_account_permission_json() { print -r -- "$3"; }
ensure_contract_alias_namespace selected.toml "$ALIAS"
'''], cwd=ROOT, text=True, capture_output=True, env={**os.environ,
            "SORASWAP_ROOT": str(ROOT), "PERMISSIONS": json.dumps(permissions or []),
            "PRODUCTION": str(int(production)), "ALIAS": alias})

    def test_standalone_probe_uses_owned_soraswap_namespace(self):
        result = self.provision("npb20261024::soraswap.universal")
        self.assertEqual(result.returncode, 0, result.stderr)
        lines = result.stdout.splitlines()
        self.assertEqual(lines[0], "SNS:soraswap")
        self.assertEqual(json.loads(lines[1]), domain_permission("soraswap.universal"))

    def test_existing_namespace_grant_makes_no_mutations(self):
        result = self.provision("npb20261024::soraswap.universal",
            permissions=[domain_permission("soraswap.universal")], production=True)
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertEqual(result.stdout, "")

    def test_production_missing_grant_and_malformed_alias_fail_before_mutation(self):
        for alias, production in [("npb20261024::soraswap.universal", True),
                                  ("npb20261024::universal", False),
                                  ("npb20261024::batch_amm.universal", False),
                                  ("npb20261024::soraswap.other", False)]:
            with self.subTest(alias=alias, production=production):
                result = self.provision(alias, production=production)
                self.assertNotEqual(result.returncode, 0)
                self.assertEqual(result.stdout, "")


if __name__ == "__main__":
    unittest.main()
