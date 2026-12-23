"""Exact native asset permissions must follow the live definition's balance policy."""
import json
import os
import re
from pathlib import Path
import subprocess
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[1]


class ContractPermissionTests(unittest.TestCase):
    def permission(self, definition, *, ensure=False, query_status=0):
        return subprocess.run(
            ['zsh', '-c', '''
source "$SORASWAP_ROOT/scripts/common.sh"
iroha_cli_json() {
  [[ "$*" == '--config selected.toml ledger asset definition get --id asset-id' ]] || return 90
  print -r -- "$DEFINITION_JSON"
  return "$QUERY_STATUS"
}
ensure_exact_account_permission_json() {
  [[ "$1" == selected.toml && "$2" == grantee ]] || return 91
  print -r -- "$3"
}
if [[ "$ENSURE" == 1 ]]; then
  ensure_contract_transfer_permission selected.toml grantee owner asset-id
else
  contract_transfer_permission_json selected.toml owner asset-id
fi
'''], cwd=ROOT, text=True, capture_output=True,
            env={**os.environ, 'SORASWAP_ROOT': str(ROOT),
                 'DEFINITION_JSON': json.dumps(definition), 'QUERY_STATUS': str(query_status),
                 'ENSURE': str(int(ensure))},
        )

    def test_global_asset_permissions_use_exact_unscoped_source_bucket(self):
        result = self.permission({'id': 'asset-id', 'balance_scope_policy': 'Global'}, ensure=True)
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertEqual(json.loads(result.stdout), {
            'name': 'CanTransferAsset', 'payload': {'asset': 'asset-id#owner'},
        })

    def test_missing_restricted_unknown_or_wrong_definition_never_defaults_to_global(self):
        for definition in [None, {}, {'id': 'asset-id'},
                           {'id': 'asset-id', 'balance_scope_policy': 'DataspaceRestricted'},
                           {'id': 'asset-id', 'balance_scope_policy': 'Unknown'},
                           {'id': 'different', 'balance_scope_policy': 'Global'}]:
            with self.subTest(definition=definition):
                result = self.permission(definition, ensure=True)
                self.assertNotEqual(result.returncode, 0)
                self.assertEqual(result.stdout, '')

    def test_failed_live_query_never_grants_permission(self):
        result = self.permission({'id': 'asset-id', 'balance_scope_policy': 'Global'},
                                 ensure=True, query_status=8)
        self.assertNotEqual(result.returncode, 0)
        self.assertEqual(result.stdout, '')

    def test_local_operator_permission_batch(self):
        grant = {'name': 'CanUseContractPermission',
                 'payload': {'contract': 'pool', 'permission': 'Admin'}}
        lifecycle = {'name': 'CanInvokeContractEntrypoint',
                     'payload': {'contract': 'pool', 'entrypoint': 'hajimari'}}
        other_grant = {'name': grant['name'],
                       'payload': {'contract': 'router', 'permission': 'Admin'}}
        shell = '''
source "$SORASWAP_ROOT/scripts/common.sh"
ensure_iroha_cli_bin() { SORASWAP_ACTIVE_IROHA_CLI_BIN="$GRANTS.cli"; }
materialize_cli_compatible_config() { soraswap_secure_temp_file cli-config; }
functions[real_unlink_owned_file]=$functions[soraswap_secure_unlink_owned_file]
soraswap_secure_unlink_owned_file() {
  if [[ ! -e "$GRANTS.attempts" && "$CASE" == "cleanup replacement" ]]; then
    mv "$1" "$GRANTS.original"
    print -r -- unrelated > "$1"
    chmod 600 "$1"
  fi
  print -r -- "$1" >> "$GRANTS.attempts"
  if [[ "$CASE" == "cleanup retry" && ! -e "$GRANTS.retry" ]]; then
    touch "$GRANTS.retry"
    return 1
  fi
  real_unlink_owned_file "$1"
}
account_permissions_json() {
  [[ "$1" == local.toml && "$2" == operator ]] || return 90
  if [[ -f "$GRANTS" ]]; then
    print -r -- "$AFTER"
  else
    [[ "$BEFORE" != failed ]] || return 1
    print -r -- "$BEFORE"
  fi
}
iroha_cli_with_authority_fee() {
  [[ "$*" == "local.toml tx stdin" ]] || return 91
  cat > "$GRANTS"
  return "$SUBMIT_STATUS"
}
ensure_local_bootstrap_operator_permissions local.toml operator "$PERMISSIONS"
'''
        for case, before, after, submit_status, public_env, success, missing in [
            ('partial', [lifecycle, other_grant], [grant, lifecycle], 0, '', True, [grant]),
            ('all missing', [], [grant, lifecycle], 0, '', True, [grant, lifecycle]),
            ('already present', [grant, lifecycle], [], 0, '', True, None),
            ('lost response', [], [grant, lifecycle], 1, '', True, [grant, lifecycle]),
            ('incomplete readback', [], [other_grant, lifecycle], 0, '', False, [grant, lifecycle]),
            ('failed inventory', None, [], 0, '', False, None),
            ('public config', [], [], 0, 'testnet', False, None),
            ('encoder failure', [], [], 0, '', False, None),
            ('cleanup retry', [], [grant, lifecycle], 0, '', False, None),
            ('cleanup replacement', [], [grant, lifecycle], 0, '', False, None),
        ]:
            with self.subTest(case=case), tempfile.TemporaryDirectory() as directory:
                grants_file = Path(directory) / 'submitted.json'
                cli = grants_file.with_suffix('.json.cli')
                cli.write_text('''#!/bin/zsh
[[ "$1" == --machine && "$2" == --config && -f "$3" && "$4" == --emit-instructions &&
   "${*:5}" == "account permission grant --id operator" ]] || exit 92
[[ "$ENCODE_FAIL" == 0 ]] || exit 93
jq -Rc '[.]'
''')
                cli.chmod(0o700)
                result = subprocess.run(
                    ['zsh', '-c', shell], cwd=ROOT, text=True, capture_output=True,
                    env={**os.environ, 'SORASWAP_ROOT': str(ROOT), 'SORASWAP_PUBLIC_ENV': public_env,
                         'PERMISSIONS': '\n'.join(map(json.dumps, (grant, lifecycle, grant))),
                         'BEFORE': 'failed' if before is None else json.dumps(before),
                         'AFTER': json.dumps(after), 'SUBMIT_STATUS': str(submit_status),
                         'ENCODE_FAIL': str(int(case == 'encoder failure')),
                         'CASE': case, 'TMPDIR': directory, 'GRANTS': str(grants_file)},
                )
                self.assertEqual(result.returncode == 0, success, result.stderr)
                attempts = Path(str(grants_file) + '.attempts')
                if case.startswith('cleanup '):
                    first, retry = attempts.read_text().splitlines()
                    self.assertEqual(first, retry)
                if case == 'cleanup replacement':
                    self.assertIn('could not confirm private file cleanup', result.stderr)
                    self.assertEqual(Path(first).read_text(), 'unrelated\n')
                else:
                    self.assertEqual(list(Path(directory).glob('soraswap-cli-config.*')), [])
                if missing is None:
                    self.assertFalse(grants_file.exists())
                else:
                    self.assertEqual(list(map(json.loads, json.loads(grants_file.read_text()))),
                                     missing)


    def test_bootstrap_grants_native_callback_subjects_the_declared_role(self):
        source = (ROOT / 'scripts/bootstrap_contract_state.sh').read_text()
        records = source[source.index('record_subject_permission() {'):source.index('provision_transfer_effect() {')]
        modules = {
            'dlmm_pool': 'dlmm/dlmm_pool', 'batch_epoch_auction': 'batch_amm/epoch_auction',
            'escrow_conditional_escrow': 'escrow/conditional_escrow',
            'launchpad_sale_factory': 'launchpad/sale_factory', 'perps_engine': 'perps/perps_engine',
            'options_factory': 'options/factory', 'cover_policy_manager': 'cover/policy_manager',
            'vaults_manager': 'vaults/manager', 'dlmm_hooks_manager': 'dlmm_hooks/hook_manager',
        }
        for scope in ('foundation', 'full'):
            expected = []
            setup = ['config=selected.toml', f'bootstrap_scope={scope}', 'nested_subject_permissions_json=\'[]\'']
            for index, (variable, module) in enumerate(modules.items()):
                setup.extend([f'{variable}_contract={variable}-address', f'{variable}_contract_subject={variable}-subject'])
                if scope == 'foundation' and index >= 3:
                    continue
                contract = (ROOT / 'contracts' / f'{module}.ko').read_text()
                callback = re.search(r'trigger \w+ -> (\w+)', contract).group(1)
                role = re.search(r'fn ' + callback + r'\([^)]*\) authorize\((\w+)\)', contract).group(1)
                expected.append({'account': f'{variable}-subject', 'permission': {
                    'name': 'CanUseContractPermission',
                    'payload': {'contract': f'{variable}-address', 'permission': role},
                }})
            script = '\n'.join(setup) + '\nensure_contract_permission() { [[ "$1" == selected.toml && "$2" == *-subject && "$3" == *-address ]]; }\n' + records + '\nprint -r -- "$nested_subject_permissions_json"'
            result = subprocess.run(['zsh', '-c', script], cwd=ROOT, text=True, capture_output=True)
            self.assertEqual(result.returncode, 0, result.stderr)
            self.assertCountEqual(json.loads(result.stdout), expected)

    def test_rejected_grants_require_exact_live_readback(self):
        commands = [
            'ensure_exact_account_permission_json selected.toml grantee "$PERMISSION"',
            'ensure_can_register_trigger_permission selected.toml grantee',
            'ensure_can_execute_trigger_permission selected.toml grantee trigger-id',
        ]
        for command in commands:
            for visible in (False, True):
                with self.subTest(command=command, visible=visible), tempfile.TemporaryDirectory() as directory:
                    result = subprocess.run(['zsh', '-c', '''
source "$SORASWAP_ROOT/scripts/common.sh"
SORASWAP_LEDGER_SUBMIT_RETRY_ATTEMPTS=1
SORASWAP_LEDGER_SUBMIT_RETRY_DELAY_SECS=0
soraswap_production_operator_permission_grant_forbidden() { return 1; }
account_has_exact_permission_json() { [[ "$VISIBLE" == 1 && -f "$MARKER" ]]; }
account_has_can_register_trigger_permission() { account_has_exact_permission_json; }
account_has_can_execute_trigger_permission() { account_has_exact_permission_json; }
iroha_cli_with_authority_fee() {
  cat >/dev/null
  touch "$MARKER"
  print -u2 'Rejected: Repetition of `Grant`'
  return 1
}
eval "$GRANT_COMMAND"
'''], cwd=ROOT, text=True, capture_output=True, env={**os.environ,
                        'SORASWAP_ROOT': str(ROOT), 'VISIBLE': str(int(visible)),
                        'MARKER': str(Path(directory) / 'submitted'), 'GRANT_COMMAND': command,
                        'PERMISSION': json.dumps({'name': 'CanUseContractPermission',
                            'payload': {'contract': 'contract-address', 'permission': 'Admin'}})})
                    self.assertEqual(result.returncode == 0, visible, result.stderr)


if __name__ == '__main__':
    unittest.main()
