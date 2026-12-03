"""Deployment evidence must preserve the verified native manifest without fallbacks."""
import json
import os
from pathlib import Path
import subprocess
import tempfile
import unittest

from native_deployment_fixture import hash_literal, response

ROOT = Path(__file__).resolve().parents[1]


class DeploymentManifestTests(unittest.TestCase):
    def test_evidence_redaction_preserves_exact_json_numbers(self):
        numbers = '2509.9850224663005491762356465302,9.9850224663005491762356465302,-0,1.2300e-45'
        payload = '{"amounts":[' + numbers + '],"token":0.12345}'
        result = subprocess.run(
            ['zsh', '-c', 'source "$SORASWAP_ROOT/scripts/common.sh"; soraswap_redact_sensitive_text'],
            input=payload, capture_output=True, text=True,
            env={**os.environ, 'SORASWAP_ROOT': str(ROOT)},
        )
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertEqual(result.stdout.strip(), '{"amounts":[' + numbers + '],"token":"[redacted]"}')

    def invoke(self, output, *, compiled=None, query_status=0):
        with tempfile.TemporaryDirectory() as tmp:
            directory = Path(tmp)
            (directory / 'client.toml').touch()
            (directory / 'artifact.to').write_bytes(b'fixture')
            (directory / 'compiled.json').write_text(json.dumps(compiled or self.manifest))
            result = subprocess.run(['zsh', '-c', '''
source "$SORASWAP_ROOT/scripts/common.sh"
iroha_cli_json() {
  print -r -- "native diagnostic" >&2
  [[ "$8" == --out ]] || return 90
  print -r -- "$NATIVE_OUTPUT" > "$9"
  return "$QUERY_STATUS"
}
compiled_path_for() { print -r -- "$RUN_DIR/artifact.to"; }
write_deployment_manifest "$RUN_DIR/compiled.json" "$RUN_DIR/published.json" local fixture.contract \
  20261024T000000Z contracts/fixture.ko "$RUN_DIR/client.toml"
'''], text=True, capture_output=True, env={**os.environ, 'SORASWAP_ROOT': str(ROOT),
                 'RUN_DIR': str(directory), 'NATIVE_OUTPUT': output, 'QUERY_STATUS': str(query_status)})
            published = directory / 'published.json'
            return result, json.loads(published.read_text()) if published.exists() else None

    def setUp(self):
        self.manifest = {'code_hash': hash_literal('a' * 64), 'abi_hash': hash_literal('b' * 64),
                         'entrypoints': [{'name': 'current_entrypoint'}]}

    def test_native_manifest_retains_hash_literals_and_adds_evidence_metadata(self):
        result, evidence = self.invoke(json.dumps(self.manifest))
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertEqual(evidence, {**self.manifest, 'generated_at': '20261024T000000Z',
                                   'environment': 'local', 'contract_key': 'fixture.contract',
                                   'contract_source': 'contracts/fixture.ko'})

    def test_failed_inspection_or_ambiguous_stdout_never_publishes_fallback(self):
        for output, status in [(json.dumps(self.manifest), 1),
                               ('diagnostic\n' + json.dumps(self.manifest), 0),
                               (json.dumps(self.manifest) * 2, 0)]:
            with self.subTest(output=output, status=status):
                result, evidence = self.invoke(output, query_status=status)
                self.assertNotEqual(result.returncode, 0)
                self.assertIsNone(evidence)

    def test_stale_compiled_manifest_never_receives_new_artifact_hashes(self):
        result, evidence = self.invoke(json.dumps(self.manifest),
                                       compiled={**self.manifest, 'abi_hash': hash_literal('c' * 64)})
        self.assertNotEqual(result.returncode, 0)
        self.assertIn('does not match verified bytecode', result.stderr)
        self.assertIsNone(evidence)

    def test_live_confirmation_preserves_the_native_receipt(self):
        native = response()
        with tempfile.TemporaryDirectory() as tmp:
            record = Path(tmp) / 'record.json'
            record.write_text(json.dumps({
                'contract_key': 'fixture.contract', 'response': native,
                'contract_address': native['receipt']['contract_address'],
                'contract_alias': native['receipt']['contract_alias'], 'dataspace_id': '0'}))
            result = subprocess.run(['zsh', '-c', '''
source "$SORASWAP_ROOT/scripts/common.sh"
deployment_record_matches_current_schema() { return 0; }
chain_fingerprint_json_or_null() { print null; }
contract_code_bytes_visible_by_code_hash() { return 0; }
contract_liveness_probe_entrypoint_for_key() { return 1; }
contract_alias_resolve_json() {
  print -r -- '{"contract_address":"irohac1fixtureaddress","dataspace":"0"}'
}
live_contract_deployment_from_record unused "$RECORD" "$EXPECTED_CODE" testnet
'''], capture_output=True, text=True, env={**os.environ,
                'SORASWAP_ROOT': str(ROOT), 'RECORD': str(record),
                'EXPECTED_CODE': native['receipt']['code_hash'][5:69].lower()})
            self.assertEqual(result.returncode, 0, result.stderr)
            self.assertEqual(json.loads(result.stdout), native['receipt'])

    def test_deployment_response_requires_one_native_json_object(self):
        native = response()
        encoded = json.dumps(native)
        for output, accepted in [(encoded, True), (encoded + encoded, False),
                                 ('diagnostic\n' + encoded, False),
                                 (json.dumps([native]), False), (json.dumps(response(address="sorac1retired")), False),
                                 ('null', False)]:
            with self.subTest(output=output):
                result = subprocess.run(['zsh', '-c', '''
source "$SORASWAP_ROOT/scripts/common.sh"
normalize_contract_deploy_response_json "$NATIVE_OUTPUT"
'''], capture_output=True, text=True, env={**os.environ,
                    'SORASWAP_ROOT': str(ROOT), 'NATIVE_OUTPUT': output})
                self.assertEqual(result.returncode == 0, accepted, result.stderr)
                if accepted:
                    self.assertEqual(json.loads(result.stdout), native)

    def test_phase_guard_accepts_native_authorization_but_rejects_secret_fields(self):
        native = response()
        authorization = native['preflight']['authorization']
        variants = [(authorization, True), ('Bearer fixture-secret', False),
                    ({**authorization, 'token': 'fixture-secret'}, False),
                    ({**authorization, 'account_exists': 'true'}, False),
                    ({**authorization, 'manage_alias_permission': {
                        'name': 'CanManageAccountAlias',
                        'payload': {'scope': {'token': 'fixture-secret'}}}}, False)]
        with tempfile.TemporaryDirectory() as tmp:
            evidence = Path(tmp) / 'deployment.json'
            for value, accepted in variants:
                with self.subTest(authorization=value):
                    native['preflight']['authorization'] = value
                    evidence.write_text(json.dumps(native))
                    result = subprocess.run(['zsh', '-c', '''
source "$1"
release_phase_guard_require_no_sensitive_diagnostic_leaks fixture-release "$2"
''', 'phase-guard', str(ROOT / 'scripts/release_phase_guards.sh'), str(evidence)],
                        capture_output=True, text=True)
                    self.assertEqual(result.returncode == 0, accepted, result.stderr)
                    self.assertNotIn('fixture-secret', result.stderr)

    def test_manifest_entrypoint_authorizations_survive_evidence_redaction(self):
        manifest = dict(self.manifest, compiler_fingerprint="kotodama_lang/test",
                        permissions=[{"name": "Admin", "scope": {"kind": "Instance", "value": None}}])
        policies = [{"kind": "Permission", "value": "Admin"}, {"kind": "Anyone", "value": None},
                    {"kind": "RuntimeLifecycle", "value": None}]
        for policy, accepted in [(p, True) for p in policies] + [
                ({"kind": "Permission", "value": "Undeclared"}, False),
                ({"kind": "Anyone", "value": "credential"}, False),
                ({"kind": "Anyone", "value": None, "token": "credential"}, False)]:
            with self.subTest(policy=policy), tempfile.TemporaryDirectory() as tmp:
                manifest["entrypoints"] = [{"name": "entry", "authorization": policy}]
                path = Path(tmp) / "manifest.json"
                path.write_text(json.dumps(manifest))
                result = subprocess.run(["zsh", "-c", '''
source "$1/scripts/common.sh"
source "$1/scripts/release_phase_guards.sh"
soraswap_redact_sensitive_text < "$2"
release_phase_guard_require_no_sensitive_diagnostic_leaks test "$2"
''', "test", str(ROOT), str(path)], capture_output=True, text=True)
                self.assertEqual(result.returncode == 0, accepted, result.stderr)
                expected = policy if accepted else "[redacted]"
                self.assertEqual(json.loads(result.stdout)["entrypoints"][0]["authorization"], expected)

    def test_code_lookup_uses_exact_dataspace_and_removes_owned_output(self):
        with tempfile.TemporaryDirectory() as tmp:
            trace = Path(tmp) / 'output-path'
            result = subprocess.run(['zsh', '-c', '''
source "$SORASWAP_ROOT/scripts/common.sh"
iroha_cli() {
  [[ "$1 $2 $3 $4 $5 $6 $7 $8 $9" == '--config selected.toml contract code get --dataspace-id 7 --code-hash bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb' ]] || return 90
  [[ "$10" == '--out' ]] || return 91
  print -r -- "$11" > "$TRACE"
  print bytecode > "$11"
}
contract_code_bytes_visible_by_code_hash selected.toml bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb 7
'''], capture_output=True, text=True, env={**os.environ,
                'SORASWAP_ROOT': str(ROOT), 'TRACE': str(trace)})
            self.assertEqual(result.returncode, 0, result.stderr)
            self.assertFalse(Path(trace.read_text().strip()).exists())


if __name__ == '__main__':
    unittest.main()
