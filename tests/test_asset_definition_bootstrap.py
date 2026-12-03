"""First-release helper assets use an explicit native immutable home."""
import json
import os
from pathlib import Path
import subprocess
import unittest

ROOT = Path(__file__).resolve().parents[1]


class AssetDefinitionBootstrapTests(unittest.TestCase):
    def invoke(self, *, exists=False, definition=None, resolved='asset-id', status=0,
               domain='soraswap.universal', canonical=False, permissions=(),
               production=False, owner='authority'):
        definition = definition if definition is not None else {
            'id': 'asset-id', 'owning_domain': 'soraswap.universal',
            'balance_scope_policy': 'Global', 'spec': {'scale': 0},
        }
        return subprocess.run(['zsh', '-c', '''
source "$SORASWAP_ROOT/scripts/common.sh"
SORASWAP_AUTHORITY=authority
asset_definition_alias_exists() { [[ "$EXISTS" == 1 ]]; }
asset_definition_id_for_alias() { print -r -- "$RESOLVED"; }
account_has_exact_permission_json() {
  jq -e --argjson expected "$3" 'any(.[]; . == $expected)' <<<"$PERMISSIONS" >/dev/null
}
soraswap_production_operator_permission_grant_forbidden() { [[ "$PRODUCTION" == 1 ]]; }
ensure_exact_account_permission_json() { print -r -- "GRANT:$3" >&2; }
iroha_cli_json() {
  if [[ "$*" == '--config selected.toml ledger domain get --id soraswap.universal' ]]; then
    jq -cn --arg owner "$DOMAIN_OWNER" '{id:"soraswap.universal",owned_by:$owner}'
    return
  fi
  [[ "$*" == '--config selected.toml ledger asset definition get --id asset-id' ]] || return 90
  print -r -- "$DEFINITION_JSON"
}
iroha_cli_with_authority_fee() {
  print -r -- "MUTATE: $*" >&2
  print -r -- 'Repeated instruction'
  return "$SUBMIT_STATUS"
}
if [[ "$CANONICAL" == 1 ]]; then
  require_asset_definition_alias selected.toml asset-id xor#universal
else
  ensure_asset_definition_alias selected.toml asset-id usdt usdt#soraswap.universal 0 "$DOMAIN"
fi
'''], cwd=ROOT, text=True, capture_output=True, env={**os.environ,
            'SORASWAP_ROOT': str(ROOT), 'EXISTS': str(int(exists)),
            'DEFINITION_JSON': json.dumps(definition), 'RESOLVED': resolved,
            'SUBMIT_STATUS': str(status), 'DOMAIN': domain, 'CANONICAL': str(int(canonical)),
            'PERMISSIONS': json.dumps(permissions), 'PRODUCTION': str(int(production)),
            'DOMAIN_OWNER': owner})

    @staticmethod
    def namespace_permission(name='CanManageAssetDefinitionAlias', domain='soraswap.universal'):
        return {'name': name, 'payload': {'scope': {'scope': 'domain', 'value': domain}}}

    def test_registration_names_immutable_home_and_balance_policy(self):
        result = self.invoke()
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertIn('--domain soraswap.universal --balance-policy global', result.stdout)
        self.assertNotIn('--global-home', result.stdout)
        grants = [json.loads(line.removeprefix('GRANT:')) for line in result.stderr.splitlines()
                  if line.startswith('GRANT:')]
        self.assertEqual(grants, [self.namespace_permission()])

    def test_asset_alias_capability_is_independent_and_domain_scoped(self):
        for permission in [self.namespace_permission('CanManageAccountAlias'),
                           self.namespace_permission(domain='other.universal')]:
            with self.subTest(permission=permission):
                result = self.invoke(permissions=[permission])
                self.assertEqual(result.returncode, 0, result.stderr)
                self.assertIn('GRANT:' + json.dumps(self.namespace_permission(), separators=(',', ':')),
                              result.stderr)

    def test_production_requires_existing_asset_alias_capability(self):
        result = self.invoke(production=True)
        self.assertNotEqual(result.returncode, 0)
        self.assertIn('preprovisioned CanManageAssetDefinitionAlias', result.stderr)
        self.assertNotIn('MUTATE:', result.stdout + result.stderr)
        self.assertNotIn('GRANT:', result.stdout + result.stderr)
        result = self.invoke(production=True, permissions=[self.namespace_permission()])
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertNotIn('GRANT:', result.stdout + result.stderr)

    def test_foreign_domain_cannot_originate_asset_alias_capability(self):
        result = self.invoke(owner='foreign')
        self.assertNotEqual(result.returncode, 0)
        self.assertIn('not owned by the configured authority', result.stderr)
        self.assertNotIn('MUTATE:', result.stdout + result.stderr)
        self.assertNotIn('GRANT:', result.stdout + result.stderr)

    def test_existing_helper_requires_matching_home_policy_scale_and_id(self):
        result = self.invoke(exists=True)
        self.assertEqual(result.returncode, 0, result.stderr)
        for field, value in [('owning_domain', None), ('balance_scope_policy', 'DataspaceRestricted'),
                             ('spec', {'scale': 6}), ('id', 'wrong-id')]:
            with self.subTest(field=field):
                definition = {'id': 'asset-id', 'owning_domain': 'soraswap.universal',
                              'balance_scope_policy': 'Global', 'spec': {'scale': 0}, field: value}
                result = self.invoke(exists=True, definition=definition)
                self.assertNotEqual(result.returncode, 0)
                self.assertNotIn('MUTATE:', result.stdout + result.stderr)

    def test_failed_registration_never_promotes_duplicate_rejection(self):
        result = self.invoke(status=1)
        self.assertNotEqual(result.returncode, 0)
        self.assertIn('Repeated instruction', result.stderr)

    def test_canonical_global_assets_are_verified_without_registration(self):
        for resolved, expected in [('asset-id', 0), ('wrong-id', 1)]:
            with self.subTest(resolved=resolved):
                result = self.invoke(resolved=resolved, canonical=True)
                self.assertEqual(result.returncode, expected, result.stderr)
                self.assertNotIn('MUTATE:', result.stdout + result.stderr)

    def test_alias_outside_explicit_home_is_rejected_before_registration(self):
        result = self.invoke(domain='unrelated.universal')
        self.assertNotEqual(result.returncode, 0)
        self.assertNotIn('MUTATE:', result.stdout + result.stderr)


if __name__ == '__main__':
    unittest.main()
