"""Native account/transaction commands and exact account readback boundaries."""
import binascii
import json
import os
from pathlib import Path
import subprocess
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[1]
SUCCESS = {'Ok': [], 'batch_transfer_outcomes': [], 'contract_events': [],
           'nexus_fee_receipt': None}


class NativeCliRouteTests(unittest.TestCase):
    def run_shell(self, script, **env):
        return subprocess.run(
            ['zsh', '-c', 'source "$SORASWAP_ROOT/scripts/common.sh"\n' + script],
            cwd=ROOT, text=True, capture_output=True,
            env={**os.environ, 'SORASWAP_ROOT': str(ROOT), **env},
        )

    def test_explorer_rejection_message_belongs_to_the_requested_transaction(self):
        body = "AB" * 32
        literal = f"hash:{body}"
        detail = {"hash": f"{literal}#{binascii.crc_hqx(literal.encode(), 65535):04X}",
                  "status": "Rejected", "rejection_reason": {"message": "IVM fault: OutOfGas"}}
        script = '''
torii_base_from_config() { print https://fixture.invalid; }
soraswap_curl_for_config() { print -r -- "$DETAIL"; }
explorer_transaction_rejection_message fixture "$TX"
'''
        for changes, matches in [({}, True), ({"status": "Applied"}, False),
                                 ({"hash": detail["hash"][:-4] + "0000"}, False),
                                 ({"rejection_reason": None}, False)]:
            with self.subTest(changes=changes):
                result = self.run_shell(script, DETAIL=json.dumps({**detail, **changes}), TX=body.lower())
                self.assertEqual(result.returncode == 0, matches, result.stderr)
                self.assertEqual(result.stdout.strip(), "IVM fault: OutOfGas" if matches else "")

    def test_pipeline_readback_matches_requested_scope_and_hash(self):
        tx_hash = "ab" * 32
        response = {"hash": tx_hash, "scope": "global", "resolved_from": "state",
                    "status": {"kind": "Committed", "block_height": 42}}
        script = '''
torii_base_from_config() { print https://fixture.invalid; }
soraswap_curl_for_config() { print -r -- "$DETAIL"; print 200; }
pipeline_transaction_status_json fixture "$TX" global
'''
        for changes in ({}, {"scope": "local"}, {"hash": "ef" * 32}):
            with self.subTest(changes=changes):
                result = self.run_shell(script, DETAIL=json.dumps({**response, **changes}), TX=tx_hash)
                self.assertEqual(result.returncode == 0, not changes, result.stderr)

    def test_public_chain_preparation_requires_a_live_fingerprint(self):
        cached = json.dumps({"torii_url": "https://taira.sora.org", "chain": "saved", "block_1_hash": "saved"})
        for environment in ("testnet", "production"):
            with self.subTest(environment=environment):
                completed = self.run_shell(
                    'current_chain_fingerprint_json() { return 1; }\n'
                    'torii_base_from_config() { echo fixture; }\n'
                    'archive_deployment_evidence_for_chain_reset() { echo archived; }\n'
                    'write_chain_fingerprint_snapshot() { echo published; }\n'
                    'prepare_env_chain_state "$TARGET" fixture',
                    TARGET=environment, SORASWAP_CHAIN_FINGERPRINT_JSON=cached,
                )
                self.assertNotEqual(completed.returncode, 0)
                self.assertEqual(completed.stdout, "")
                self.assertIn("unable to derive chain fingerprint", completed.stderr)

    def test_genesis_requires_the_configured_native_hash_at_height_one(self):
        def literal(body):
            tagged = f"hash:{body}"
            return f"{tagged}#{binascii.crc_hqx(tagged.encode('ascii'), 65535):04X}"

        selected = literal("AB" * 32)
        for height, observed, configured, accepted in [
            (1, selected, selected, True),
            (2, selected, selected, False),
            (True, selected, selected, False),
            (1, literal("CD" * 32), selected, False),
            (1, selected[:-4] + "0000", selected[:-4] + "0000", False),
            (1, literal("AA" * 32), literal("AA" * 32), False),
            (1, "ab" * 32, selected, False),
        ]:
            with self.subTest(height=height, observed=observed, configured=configured):
                result = self.run_shell(
                    'soraswap_genesis_hash_hex "$EXPECTED" <<<"$BLOCK"',
                    EXPECTED=configured, BLOCK=json.dumps({"height": height, "hash": observed}),
                )
                self.assertEqual(result.returncode == 0, accepted, result.stderr)
                self.assertEqual(result.stdout.strip(), "ab" * 32 if accepted else "")

    def test_contract_address_classifier_uses_the_network_independent_native_prefix(self):
        payload = 'qyqqqqqqqqqqqq8y2pcrtkxvkrn5nt74kjjkjcst6kc56qcqa2dqp'
        for prefix, accepted in [('irohac1', True), ('sorac1', False), ('tairac1', False)]:
            with self.subTest(prefix=prefix):
                result = self.run_shell('is_contract_address_literal "$ADDRESS"',
                                        ADDRESS=prefix + payload)
                self.assertEqual(result.returncode == 0, accepted, result.stderr)

    def test_account_read_requires_exact_current_native_identity(self):
        for value, valid in [({'account_id': 'account'}, True),
                             ({'account_id': 'other'}, False),
                             ({'id': 'account'}, False),
                             ({'result': {'account_id': 'account'}}, False),
                             (None, False)]:
            with self.subTest(value=value):
                result = self.run_shell('''
iroha_cli_json() {
  [[ "$*" == '--config selected.toml account get --id account' ]] || return 90
  print -r -- "$ACCOUNT_JSON"
}
soraswap_curl_for_config() { print -u2 'unexpected HTTP fallback'; return 91; }
account_exists selected.toml account
''', ACCOUNT_JSON=json.dumps(value))
                self.assertEqual(result.returncode == 0, valid, result.stderr)
                self.assertNotIn('unexpected HTTP fallback', result.stderr)

    def test_failed_or_multiple_json_readbacks_never_report_account_present(self):
        for output, status in [('{"account_id":"account"}', '1'),
                               ('{"account_id":"account"}\n{"account_id":"account"}', '0')]:
            result = self.run_shell('''
iroha_cli_json() { print -r -- "$ACCOUNT_JSON"; return "$QUERY_STATUS"; }
account_exists selected.toml account
''', ACCOUNT_JSON=output, QUERY_STATUS=status)
            self.assertNotEqual(result.returncode, 0)

    def test_account_registration_uses_native_command(self):
        result = self.run_shell('''
account_exists() { return 1; }
SORASWAP_PUBLIC_ENV=local
iroha_cli_with_authority_fee() {
  [[ "$*" == 'selected.toml account register --id account' ]] || return 90
  print registered
}
ensure_account_registered selected.toml account
''')
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertIn('registered', result.stdout)

    def test_local_oracle_fees_are_transferred_from_the_deployer(self):
        with tempfile.TemporaryDirectory() as directory:
            balance_file = Path(directory) / 'balance'
            balance_file.write_text('12.75')
            result = self.run_shell('''
soraswap_prepare_oracle_client_config() { SORASWAP_ACTIVE_ORACLE_ACCOUNT=oracle; }
ensure_account_registered() { [[ "$*" == 'client oracle' ]]; }
public_env_for_config() { return 1; }
fee_asset_definition_id_for_config() { print fee; }
asset_value_for_account_id() { [[ "$*" == 'client fee oracle' ]] && cat "$BALANCE"; }
authority_from_config() { print deployer; }
iroha_cli_with_authority_fee() {
  [[ "$*" == 'client ledger asset transfer --definition fee --account deployer --to oracle --quantity 987.25' ]] || return 1
  print 1000 > "$BALANCE"
}
soraswap_ensure_oracle_account_ready client && soraswap_ensure_oracle_account_ready client
''', BALANCE=str(balance_file))
            self.assertEqual(result.returncode, 0, result.stderr)
            self.assertEqual(balance_file.read_text().strip(), '1000')

    def test_nested_call_binds_simulated_gas_with_bounded_headroom(self):
        base = {'ok': True, 'error': None, 'fault': None, 'contract_address': 'router',
                'entrypoint': 'route_swap', 'gas_limit': 1000, 'gas_used': 800}
        for changes, expected in [({}, '960'), ({'gas_used': 900}, '1000'),
                                  ({'gas_used': 1001}, None), ({'gas_used': 0}, None),
                                  ({'entrypoint': 'other'}, None), ({'ok': False}, None),
                                  ({'contract_address': 'other'}, None)]:
            with self.subTest(changes=changes):
                result = self.run_shell('''
iroha_cli_json() {
  [[ "${@:1:10}" == '--config client contract call --simulate --contract-address router --entrypoint route_swap --gas-limit' ]] || return 90
  [[ "${12}" == --args && "${13}" == '{"a":2,"z":1}' ]] || return 90
  jq -c --argjson gas "${11}" '.gas_limit = $gas' <<<"$SIMULATION"
}
soraswap_nested_call_gas_limit client router route_swap '{"z":1,"a":2}'
''', SIMULATION=json.dumps({**base, **changes}), SORASWAP_NESTED_CALL_GAS_CEILING='1000',
                     SORASWAP_SMOKE_GAS_LIMIT='500')
                self.assertEqual(result.returncode == 0, expected is not None, result.stderr)
                self.assertEqual(result.stdout.strip(), expected or '')

    def test_nested_call_resimulates_refundable_child_gas_at_the_signed_limit(self):
        result = self.run_shell('''
iroha_cli_json() {
  local limit="${11}"
  jq -cn --argjson gas "$limit" '{
    contract_address:"router",entrypoint:"route_swap",gas_limit:$gas,
    ok:($gas >= 2000000),gas_used:1401263,
    error:(if $gas >= 2000000 then null else "out of gas" end),
    fault:(if $gas >= 2000000 then null else {kind:{kind:"OutOfGas"}} end)
  }'
}
soraswap_nested_call_gas_limit client router route_swap null
''', SORASWAP_NESTED_CALL_GAS_CEILING='50000000', SORASWAP_SMOKE_GAS_LIMIT='1500000')
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertEqual(result.stdout.strip(), '2101895')

    def test_native_permission_payloads_have_canonical_lexical_order(self):
        result = self.run_shell('canonical_permission_json <<<"$PERMISSION"',
                                PERMISSION='{"name":"CanMintAssetToAccount","payload":'
                                           '{"asset_definition":"5N3DQmQr8sx9bKRU87WVkqQR6D2j","account":"who"}}')
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertEqual(result.stdout.strip(), '{"name":"CanMintAssetToAccount","payload":'
                         '{"account":"who","asset_definition":"5N3DQmQr8sx9bKRU87WVkqQR6D2j"}}')

    def test_permission_checks_request_all_native_pages(self):
        permission = {'name': 'CanUseContractPermission',
                      'payload': {'contract': 'contract', 'permission': 'Admin'}}
        items = [{'name': 'CanUseContractPermission',
                  'payload': {'contract': f'other-{index}', 'permission': 'Admin'}}
                 for index in range(101)] + [permission]
        for total in (False, True):
            page = {'items': items, 'next_cursor': None}
            if total:
                page['total'] = len(items)
            result = self.run_shell('''
iroha_cli_json() {
  [[ "$*" == '--config selected.toml account permission list --id account --all' ]] || return 90
  print -r -- "$PERMISSION_PAGE"
}
account_has_exact_permission_json selected.toml account "$EXPECTED_PERMISSION"
''', PERMISSION_PAGE=json.dumps(page), EXPECTED_PERMISSION=json.dumps(permission))
            self.assertEqual(result.returncode, 0, result.stderr)

    def test_permissions_reject_old_incomplete_or_ambiguous_pages(self):
        page = {'items': [], 'next_cursor': None}
        invalid = [[], {'items': []}, {**page, 'next_cursor': 'more'},
                   {**page, 'total': 1}, {**page, 'items': [{}]},
                   {**page, 'result': []}]
        outputs = [json.dumps(value) for value in invalid]
        outputs.append(json.dumps(page) + '\n' + json.dumps(page))
        for output in outputs:
            with self.subTest(output=output):
                result = self.run_shell('''
iroha_cli_json() { print -r -- "$PERMISSION_PAGE"; }
account_permissions_json selected.toml account
''', PERMISSION_PAGE=output)
                self.assertNotEqual(result.returncode, 0)
                self.assertEqual(result.stdout, '')

    def test_global_balance_uses_the_exact_native_collection(self):
        row = {'asset': 'aid', 'asset_alias': 'xor#universal', 'scope': 'global', 'quantity': '10.25'}
        for rows, cursor, status, expected in [
                ([row], None, 0, '10.25'), ([], None, 0, '0'), ([row, row], None, 0, None),
                ([{**row, 'scope': 'dataspace:1'}], None, 0, None), ([], 'more', 0, None),
                ([], None, 1, None)]:
            with self.subTest(rows=rows, cursor=cursor, status=status):
                result = self.run_shell("""
iroha_cli_json() {
  [[ "$1 $2 $3 $4 $5 $6 $7 $8" == '--config selected.toml ledger asset list --account alice --filter' ]] || return 91
  [[ "$9" == 'scope = "global" and asset = "aid"' ]] || return 92
  [[ "${10} ${11} ${12}" == '--select asset,asset_alias,asset_name,scope,quantity --all' ]] || return 93
  print -r -- "$PAGE"
  return "$QUERY_STATUS"
}
asset_value_for_account_id selected.toml aid alice
""", PAGE=json.dumps({'items': rows, 'next_cursor': cursor}), QUERY_STATUS=str(status))
                self.assertEqual(result.returncode == 0, expected is not None, result.stderr)
                self.assertEqual(result.stdout.strip(), expected or '')

    def test_signer_balances_cover_all_global_assets(self):
        page = {
            "items": [
                {"asset": "xor-id", "scope": "global", "quantity": "0.05"},
                {"asset": "usdt-id", "scope": "global", "quantity": "20"},
            ],
            "next_cursor": None,
        }
        result = self.run_shell('''
iroha_cli_json() {
  [[ "$*" == '--config signer.toml ledger asset list --account alice --filter scope = "global" --select asset,asset_alias,asset_name,scope,quantity --all' ]] || return 1
  print -r -- "$PAGE"
}
assets="$(account_assets_json signer.toml alice)" || exit 1
asset_value_from_account_assets_json "$assets" xor-id
''', PAGE=json.dumps(page))
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertEqual(result.stdout.strip(), "0.05")

    def test_transaction_lookup_and_tick_use_native_commands(self):
        result = self.run_shell('''
SORASWAP_TX_LOOKUP_COMMAND_TIMEOUT_SECS=3
iroha_cli_json_with_config_timeout() {
  [[ "$*" == 'selected.toml 3 tx get --hash transaction-hash' ]] || return 90
  print '{}'
}
iroha_cli_with_authority_fee() {
  [[ "$*" == 'selected.toml tx ping --msg soraswap-probe-tick --no-wait' ]] || return 91
}
committed_transaction_lookup_json selected.toml transaction-hash || exit $?
soraswap_submit_block_height_tick selected.toml probe
''')
        self.assertEqual(result.returncode, 0, result.stderr)

    def test_only_current_committed_network_execution_output_is_read(self):
        execution = {'input_index': 0, 'result': SUCCESS, 'completions': []}
        lifecycle = {'kind': 'complete', 'detail': {'effects': []}}
        c10 = {'source': {'kind': 'network', 'detail': 0}, 'result': SUCCESS,
               'completions': [], 'trigger_lifecycle': None}
        for value, valid in [
                ({'output': {'kind': 'network', 'detail': execution}}, True),
                ({'output': {'kind': 'network_with_lifecycle', 'detail': {
                    'execution': execution, 'trigger_lifecycle': lifecycle}}}, True),
                ({'output': {'kind': 'c10', 'detail': c10}}, True),
                ({'output': {'kind': 'c10', 'detail': {
                    **c10, 'source': {'kind': 'pipeline', 'detail': {}}}}}, False),
                ({'output': {'kind': 'c10', 'detail': execution}}, False),
                ({'result': SUCCESS}, False),
                ({'output': {'kind': 'time', 'detail': {'result': SUCCESS}}}, False),
                ({'output': {'kind': 'network', 'detail': {'result': {'Ok': None}}}}, False)]:
            with self.subTest(value=value):
                result = self.run_shell('''
committed_transaction_lookup_json() { print -r -- "$TX_JSON"; }
committed_transaction_result_json selected.toml transaction-hash 1 0
''', TX_JSON=json.dumps(value))
                self.assertEqual(result.returncode == 0, valid, result.stderr)
                if valid:
                    self.assertEqual(json.loads(result.stdout), SUCCESS)

    def test_success_result_requires_current_native_fields(self):
        for value, valid in [(SUCCESS, True), ({'Ok': None}, False),
                             ({**SUCCESS, 'Err': 'rejected'}, False),
                             ({**SUCCESS, 'Ok': None}, False)]:
            with self.subTest(value=value):
                result = self.run_shell('assert_transaction_result_ok "$TX_JSON"',
                                        TX_JSON=json.dumps(value))
                self.assertEqual(result.returncode == 0, valid, result.stderr)

    def test_delayed_status_retries_observation_of_the_original_call(self):
        with tempfile.TemporaryDirectory() as temp:
            result = self.run_shell("""
soraswap_contract_call_tx_committed_wait_secs() { print 1; }
soraswap_public_tx_wait_queued_stall_max_ms_for_config() { print 0; }
soraswap_require_public_submit_health_ready_for_config() { return 0; }
soraswap_record_contract_call_trace() { :; }
SORASWAP_CONTRACT_CALL_STATUS_RETRY_COUNT=1
submit_contract_call() {
  print submit >> "$RETRY_LOG"
  print '{"ok":true,"submitted":true,"tx_hash_hex":"original","entrypoint_hash_hex":"original"}'
}
wait_for_transaction_terminal_or_committed() {
  print "$2" >> "$RETRY_LOG"
  [[ -f "$READY" ]] || { touch "$READY"; return 1; }
  print '{"source":"committed","transaction_result":{"Ok":[],"batch_transfer_outcomes":[],"contract_events":[],"nexus_fee_receipt":null}}'
}
call_contract_and_wait selected.toml contract entrypoint '{}' 100
""", RETRY_LOG=str(Path(temp) / "calls"), READY=str(Path(temp) / "ready"))
            self.assertEqual(result.returncode, 0, result.stderr)
            self.assertEqual((Path(temp) / "calls").read_text().splitlines(), ["submit", "original", "original"])

    def test_pipeline_status_never_substitutes_for_committed_result(self):
        for visible in (False, True):
            with self.subTest(visible=visible):
                result = self.run_shell('''
soraswap_contract_call_tx_committed_wait_secs() { print 1; }
soraswap_public_tx_wait_queued_stall_max_ms_for_config() { print 0; }
soraswap_require_public_submit_health_ready_for_config() { return 0; }
soraswap_record_contract_call_trace() { :; }
SORASWAP_CONTRACT_CALL_STATUS_RETRY_COUNT=0
submit_contract_call() {
  print '{"ok":true,"submitted":true,"tx_hash_hex":"transaction-hash","entrypoint_hash_hex":"entrypoint-hash"}'
}
wait_for_transaction_terminal_or_committed() {
  print '{"source":"pipeline","status":{"status":{"kind":"Applied"},"scope":"global","resolved_from":"state"}}'
}
committed_transaction_result_json() {
  [[ "$VISIBLE" == 1 ]] || return 1
  print -r -- "$TX_JSON"
}
call_contract_and_wait selected.toml contract entrypoint '{}' 100
''', VISIBLE=str(int(visible)), TX_JSON=json.dumps(SUCCESS))
                self.assertEqual(result.returncode == 0, visible, result.stderr)


if __name__ == '__main__':
    unittest.main()
