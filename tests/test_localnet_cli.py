"""Local bootstrap passes current native generation options before starting peers."""
import os
from pathlib import Path
import subprocess
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[1]


class LocalnetCliTests(unittest.TestCase):
    def test_treasury_uses_selected_network_and_preserves_its_key(self):
        script = """
set -eu
source "$SORASWAP_ROOT/scripts/common.sh"
client_config_or_default() { print -r -- "$1.toml"; }
network_prefix_for_config() { if [[ "$1" == local.toml ]]; then print 753; else print 369; fi; }
iroha_cli() {
  [[ "$*" == "--config "*".toml --output-format text tools address convert --network-prefix "* ]] || return 1
  [[ "${@[-1]}" == ed0120CEF83A365F125EF1CB8F040290A4C5D23561A24CC4C6782AC07506C77003AF00 ]] || return 1
  print -r -- "treasury-${@[-2]}"
}
unset SORASWAP_TREASURY_ACCOUNT SORASWAP_LOCAL_TREASURY_CLIENT_CONFIG
DEFAULT_LOCALNET_DIR="$SORASWAP_ROOT/does-not-exist"
SORASWAP_AUTHORITY=operator
treasury_account_for_mode local
treasury_account_for_mode testnet
SORASWAP_TREASURY_ACCOUNT=selected
treasury_account_for_mode local
SORASWAP_TREASURY_ACCOUNT=operator
if treasury_account_for_mode local; then exit 10; fi
"""
        result = subprocess.run(['zsh', '-c', script], text=True, capture_output=True,
                                env={**os.environ, 'SORASWAP_ROOT': str(ROOT)})
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertEqual(result.stdout.splitlines(), ['treasury-753', 'treasury-369', 'selected'])
        self.assertIn('must differ from the signing authority', result.stderr)

    def test_generated_treasury_signer_is_private_reused_and_bound_to_the_network(self):
        with tempfile.TemporaryDirectory() as temporary:
            root = Path(temporary)
            treasury_config = root / 'treasury.client.toml'
            kagami = root / 'kagami'
            kagami.write_text(f"""#!/bin/sh
set -eu
test "$1 $2 $3 $4" = "keys --algorithm ed25519 --out-dir"
umask 077
mkdir "$5"
echo "$5" >> "$SORASWAP_LOCALNET_DIR/generated"
test -z "$FAIL_GENERATION"
echo ed0120{'11' * 32} > "$5/public.key"
echo 802620{'22' * 32} > "$5/private.key"
""")
            kagami.chmod(0o700)
            (root / 'client.toml').write_text(
                'chain = "00000000-0000-0000-0000-000000000000"\n'
                'network_id = "hash:76E40E89A1C15BC92F38A01AD445D520004E8340E94A23A6A29E8AA233F5FABF#175F"\n'
                'torii_url = "http://127.0.0.1:49180/"\n'
                '[account]\nchain_discriminant = 753\npublic_key = "operator"\nprivate_key = "fixture"\n')
            env = {key: value for key, value in os.environ.items()
                   if not key.startswith(('SORASWAP_', 'TORII_', 'IROHA_', 'CHAIN', 'ACCOUNT_', 'NETWORK_ID'))}
            env.update(SORASWAP_ROOT=str(ROOT), SORASWAP_LOCALNET_DIR=temporary,
                       KAGAMI_BIN=str(kagami), FAIL_GENERATION='')

            def run(command, *, failure=None, **overrides):
                result = subprocess.run(['zsh', '-ec', """
source "$SORASWAP_ROOT/scripts/common.sh"
account_for_public_key() { print -r -- "$2"; }
SORASWAP_AUTHORITY=operator
""" + command], env={**env, **overrides}, text=True, capture_output=True)
                self.assertNotIn('802620', result.stdout + result.stderr)
                if failure:
                    self.assertNotEqual(result.returncode, 0)
                    self.assertIn(failure, result.stderr)
                else:
                    self.assertEqual(result.returncode, 0, result.stderr)
                return result.stdout

            prepare = 'soraswap_prepare_local_treasury "$DEFAULT_LOCAL_CLIENT"'
            run(prepare, failure='local treasury custody', FAIL_GENERATION='1')
            self.assertFalse(treasury_config.exists())
            run(prepare + """
[[ "$SORASWAP_LOCAL_TREASURY_CLIENT_CONFIG" == "$DEFAULT_LOCALNET_DIR/treasury.client.toml" ]]
""")
            self.assertEqual(treasury_config.stat().st_mode & 0o777, 0o600)
            original = treasury_config.read_text()
            owner = 'ed0120' + '11' * 32
            # A fresh shell has no inherited signer from deploy.
            self.assertEqual(run("""
soraswap_select_treasury local
[[ "$SORASWAP_ACTIVE_TREASURY_GRANT_CONFIG" == "$DEFAULT_LOCALNET_DIR/treasury.client.toml" ]]
print -r -- "$SORASWAP_ACTIVE_TREASURY_ACCOUNT"
""").strip(), owner)
            run(prepare)
            generated = (root / 'generated').read_text().splitlines()
            self.assertEqual(len(generated), 2)
            self.assertTrue(all(not Path(directory).exists() for directory in generated))
            # Simulate another deploy winning the race after the existence check.
            run("""soraswap_local_keypair_json |
  soraswap_secure_client_config_tool "$SORASWAP_ROOT" local-treasury --config "$DEFAULT_LOCAL_CLIENT" --create
""", failure='destination already exists')
            self.assertTrue(treasury_config.read_text() == original)
            self.assertFalse(list(root.glob('soraswap-treasury.*')))

            signer = {'SORASWAP_LOCAL_TREASURY_CLIENT_CONFIG': str(treasury_config)}
            run(prepare, **signer, SORASWAP_TREASURY_ACCOUNT=owner)
            run(prepare, **signer, SORASWAP_TREASURY_ACCOUNT='other', failure='must own the selected treasury')
            run(prepare, SORASWAP_LOCAL_TREASURY_CLIENT_CONFIG=str(kagami), failure='generated loopback')
            run(prepare, **signer, ACCOUNT_PRIVATE_KEY='other', failure='generated loopback')
            run("""
soraswap_select_treasury local
[[ -z "$SORASWAP_ACTIVE_TREASURY_GRANT_CONFIG" && "$SORASWAP_ACTIVE_TREASURY_ACCOUNT" == "$SORASWAP_TREASURY_PUBLIC_KEY_DEFAULT" ]]
""", SORASWAP_CLIENT_CONFIG=str(root / 'other.toml'))
            run("""
soraswap_select_treasury testnet
[[ -z "$SORASWAP_ACTIVE_TREASURY_GRANT_CONFIG" && "$SORASWAP_ACTIVE_TREASURY_ACCOUNT" == selected ]]
""", **signer, SORASWAP_TREASURY_ACCOUNT='selected')
            for old, new in [
                (':49180/', ':49181/'),
                ('753', '369'),
                ('00000000-0000-0000-0000-000000000000', 'different'),
                ('76E40E89A1C15BC92F38A01AD445D520004E8340E94A23A6A29E8AA233F5FABF#175F',
                 '72C627C98B8B31C66716F4AB93EE9106C2609392690FE7200AC166919E582019#9B8D'),
            ]:
                with self.subTest(change=new):
                    treasury_config.write_text(original.replace(old, new))
                    run(prepare, failure='must match the generated network')
            treasury_config.write_text(original)
            treasury_config.chmod(0o644)
            run(prepare, failure='mode 0600')
            treasury_config.chmod(0o600)
            backup = root / 'backup'
            os.link(treasury_config, backup)
            run(prepare, failure='one hard link')
            treasury_config.unlink()
            treasury_config.symlink_to(backup)
            run(prepare, failure='opened securely')

    def test_only_generated_local_treasury_gets_exact_xor_shortfall(self):
        with tempfile.TemporaryDirectory() as temporary:
            root = Path(temporary)
            (root / 'client.toml').write_text(
                'chain = "00000000-0000-0000-0000-000000000000"\ntorii_url = "http://127.0.0.1:49180/"\n')
            env = {key: value for key, value in os.environ.items()
                   if not key.startswith(('SORASWAP_', 'TORII_'))}
            env.update(SORASWAP_ROOT=str(ROOT), SORASWAP_LOCALNET_DIR=temporary)
            script = """
set -eu
source "$SORASWAP_ROOT/scripts/common.sh"
SORASWAP_AUTHORITY=operator
asset_definition_id_for_alias() { print "$SORASWAP_XOR_ASSET_DEFINITION_ID"; }
asset_value_for_account_id() { print "$balance"; }
transfer_asset_balance_between_accounts() {
  [[ "$1" == "$DEFAULT_LOCAL_CLIENT" && "$2" == operator && "$3" == treasury ]] || return 1
  [[ "$4" == "$SORASWAP_XOR_ASSET_DEFINITION_ID" ]] || return 1
  print -r -- "transfer $5"
  balance=1000000
}
seed() { ensure_asset_balance_min "$DEFAULT_LOCAL_CLIENT" xor#universal treasury 1000000 "$1"; }
balance=999999.999999999
seed local
seed local
balance=10
seed local
balance=0
seed local
balance=0
if seed testnet || seed production; then exit 10; fi
if ensure_asset_balance_min "$DEFAULT_LOCAL_CLIENT" xor#universal operator 1000000; then exit 11; fi
if TORII_URL=https://other.invalid seed local; then exit 12; fi
if SORASWAP_PUBLIC_ENV=testnet seed local; then exit 13; fi
print 'chain = "other"' > "$DEFAULT_LOCAL_CLIENT"
if seed local; then exit 14; fi
"""
            result = subprocess.run(['zsh', '-c', script], env=env, text=True, capture_output=True)
            self.assertEqual(result.returncode, 0, result.stderr)
            self.assertEqual(result.stdout.splitlines(), [
                'transfer 0.000000001', 'asset balance already sufficient: xor#universal -> 1000000',
                'transfer 999990', 'transfer 1000000'])

    def test_shared_iroha_changes_rebuild_affected_tools_without_version_change(self):
        with tempfile.TemporaryDirectory() as temporary:
            root = Path(temporary)
            debug = root / 'target' / 'debug'
            debug.mkdir(parents=True)
            for name in ('iroha', 'iroha3d', 'kagami', 'koto'):
                binary = debug / name
                binary.touch(mode=0o700)
                os.utime(binary, (1, 1))
            env = {key: value for key, value in os.environ.items()
                   if not key.startswith(('SORASWAP_', 'IROHA_', 'IROHA3D_', 'KAGAMI_'))}
            env.update(SORASWAP_ROOT=str(ROOT), SORASWAP_IROHA_ROOT=str(root))
            script = """
set -eu
source "$SORASWAP_ROOT/scripts/common.sh"
cargo() { print -r -- "${@[-1]}" >> "$SORASWAP_IROHA_ROOT/builds"; }
ensure_iroha_cli_bin
ensure_kagami_bin
ensure_koto_bin
ensure_localnet_tool_bins
"""
            for crate, tools in [
                ('iroha', ['iroha', 'kagami']),
                ('iroha_sccp', ['iroha']),
                ('iroha_contract_deploy', ['kagami']),
                ('iroha_deploy', ['iroha', 'kagami']),
                ('iroha_config', ['iroha', 'kagami']),
                ('iroha_genesis', ['iroha', 'kagami']),
                ('ivm_abi', ['iroha', 'kagami', 'koto']),
                ('iroha_data_model', ['iroha', 'kagami', 'koto']),
                ('kotodama_verify', ['koto']),
                ('unrelated', []),
            ]:
                with self.subTest(crate=crate):
                    builds = root / 'builds'
                    builds.write_text('')
                    source = root / 'crates' / crate / 'src' / 'lib.rs'
                    source.parent.mkdir(parents=True)
                    source.touch()
                    result = subprocess.run(['zsh', '-c', script], env=env, text=True, capture_output=True)
                    source.unlink()
                    self.assertEqual(result.returncode, 0, result.stderr)
                    localnet = ['kagami', 'iroha3d', 'iroha'] if {'iroha', 'kagami'} & set(tools) else []
                    self.assertEqual(builds.read_text().splitlines(), tools + localnet)

            source = root / 'crates' / 'iroha_data_model' / 'src' / 'lib.rs'
            source.touch()
            os.utime(source, (2, 2))
            for name in ('iroha', 'iroha3d', 'kagami', 'koto'):
                dep_info = debug / f'{name}.d'
                dep_info.touch()
                os.utime(dep_info, (3, 3))
            builds.write_text('')
            result = subprocess.run(['zsh', '-c', script], env=env, text=True, capture_output=True)
            self.assertEqual(result.returncode, 0, result.stderr)
            self.assertEqual(builds.read_text(), '')

    def test_failed_rebuild_cannot_select_stale_tools_in_a_conditional(self):
        with tempfile.TemporaryDirectory() as temporary:
            root = Path(temporary)
            debug = root / 'target' / 'debug'
            debug.mkdir(parents=True)
            for name in ('iroha', 'iroha3d', 'kagami', 'account_literal_reencode'):
                binary = debug / name
                binary.touch(mode=0o700)
                os.utime(binary, (1, 1))
            source = root / 'crates/iroha/src/account_address.rs'
            source.parent.mkdir(parents=True)
            source.touch()
            env = {key: value for key, value in os.environ.items()
                   if not key.startswith(('SORASWAP_', 'IROHA_', 'IROHA3D_', 'KAGAMI_'))}
            env.update(SORASWAP_ROOT=str(ROOT), SORASWAP_IROHA_ROOT=str(root))
            script = """
set -eu
source "$SORASWAP_ROOT/scripts/common.sh"
cargo() { print -r -- "${@[-1]}" >> "$SORASWAP_IROHA_ROOT/builds"; return 1; }
if ensure_account_literal_reencode_bin; then exit 10; fi
if ensure_localnet_tool_bins; then exit 11; fi
[[ -z "${SORASWAP_ACTIVE_ACCOUNT_LITERAL_REENCODE_BIN:-}${SORASWAP_ACTIVE_IROHA3D_BIN:-}" ]]
"""
            result = subprocess.run(['zsh', '-c', script], env=env, text=True, capture_output=True)
            self.assertEqual(result.returncode, 0, result.stderr)
            self.assertEqual((root / 'builds').read_text().splitlines(), ['account_literal_reencode', 'kagami'])

    def test_automatic_release_node_requires_fresh_peer_tools(self):
        with tempfile.TemporaryDirectory() as temporary:
            root = Path(temporary).resolve()
            for name in ('release/iroha3d', 'debug/iroha', 'debug/kagami'):
                binary = root / 'target' / name
                binary.parent.mkdir(parents=True, exist_ok=True)
                binary.touch(mode=0o700)
                os.utime(binary, (1, 1))
            env = {key: value for key, value in os.environ.items()
                   if not key.startswith(('SORASWAP_', 'IROHA_', 'IROHA3D_', 'KAGAMI_'))}
            env.update(SORASWAP_ROOT=str(ROOT), SORASWAP_IROHA_ROOT=str(root))

            def selected(**overrides):
                return subprocess.check_output(['zsh', '-ec', '''
source "$SORASWAP_ROOT/tests/isolated_e2e.sh"
isolated_select_release_node
print -r -- "${IROHA3D_BIN:-}"
'''], text=True, env={**env, **overrides}).strip()

            self.assertEqual(selected(), str(root / 'target/release/iroha3d'))
            for crate in ('iroha_crypto', 'iroha_torii', 'iroha_kagami', 'iroha_cli', 'ivm_abi'):
                with self.subTest(crate=crate):
                    source = root / 'crates' / crate / 'src' / 'lib.rs'
                    source.parent.mkdir(parents=True)
                    source.touch()
                    self.assertEqual(selected(), '')
                    source.unlink()
            (root / 'target/debug/kagami').unlink()
            self.assertEqual(selected(), '')
            self.assertEqual(selected(IROHA3D_BIN='/usr/bin/true'), '/usr/bin/true')

    def test_explicit_cli_and_no_build_settings_select_only_requested_binaries(self):
        with tempfile.TemporaryDirectory() as temporary:
            root = Path(temporary)
            debug = root / 'target' / 'debug'
            debug.mkdir(parents=True)
            (debug / 'iroha').symlink_to('/usr/bin/true')
            env = {key: value for key, value in os.environ.items()
                   if not key.startswith(('SORASWAP_', 'IROHA_', 'IROHA3D_', 'KAGAMI_'))}
            env.update(SORASWAP_ROOT=str(ROOT), SORASWAP_IROHA_ROOT=str(root))
            script = """
source "$SORASWAP_ROOT/scripts/common.sh"
cargo() { touch "$SORASWAP_IROHA_ROOT/cargo-invoked"; return 1; }
SORASWAP_IROHA_CLI_BIN="$SORASWAP_IROHA_ROOT/missing"
if iroha_cli --version; then exit 11; fi
SORASWAP_IROHA_CLI_BIN=/usr/bin/true
ensure_iroha_cli_bin || exit 12
[[ "$SORASWAP_ACTIVE_IROHA_CLI_BIN" == "$SORASWAP_IROHA_CLI_BIN" ]] || exit 13
SORASWAP_SKIP_LOCALNET_TOOL_BUILD=1
if ensure_localnet_tool_bins; then exit 14; fi
[[ ! -e "$SORASWAP_IROHA_ROOT/cargo-invoked" ]]
"""
            result = subprocess.run(['zsh', '-c', script], env=env, text=True, capture_output=True)
            self.assertEqual(result.returncode, 0, result.stderr)
            self.assertIn('explicit SORASWAP_IROHA_CLI_BIN', result.stderr)
            self.assertIn('SORASWAP_SKIP_LOCALNET_TOOL_BUILD=1', result.stderr)

    def test_current_cadence_is_forwarded_without_retired_overrides(self):
        with tempfile.TemporaryDirectory(dir=ROOT / 'tmp') as temporary:
            root = Path(temporary)
            scripts = root / 'iroha' / 'scripts'
            scripts.mkdir(parents=True)
            wrapper = scripts / 'deploy_localnet.sh'
            wrapper.write_text("""#!/usr/bin/env bash
set -eu
cadence=
force=0
while (( $# > 0 )); do
    case "$1" in
        --block-cadence-ms) cadence="$2"; shift ;;
        --force) force=1 ;;
        --block-time-ms|--commit-time-ms) exit 1 ;;
    esac
    shift
done
[[ "$cadence" == 5000 ]]
[[ "$force" == "$EXPECT_FORCE" ]]
[[ "$IROHAD_BIN" == "$SORASWAP_LOCALNET_DIR.toolchain/debug/iroha3d" ]]
if compgen -e | grep -q '^IROHA_LOCALNET_'; then exit 1; fi
exit 92
""")
            wrapper.chmod(0o600)
            env = {key: value for key, value in os.environ.items()
                   if not key.startswith(('SORASWAP_', 'IROHA_LOCALNET_'))}
            env.update({'SORASWAP_ROOT': str(ROOT), 'SORASWAP_IROHA_ROOT': str(root / 'iroha'),
                        'SORASWAP_LOCALNET_DIR': str(root / 'network'),
                        'SORASWAP_LOCALNET_BLOCK_CADENCE_MS': '5000',
                        'IROHA3D_BIN': '/usr/bin/true', 'IROHA_BIN': '/usr/bin/true',
                        'KAGAMI_BIN': '/usr/bin/true'})
            command = ['zsh', str(ROOT / 'scripts/local_up.sh')]
            for flags, force in [([], '1'), (['--isolated'], '0')]:
                result = subprocess.run(command + flags, env=dict(env, EXPECT_FORCE=force, IROHAD_BIN='/wrong/node'),
                                        text=True, capture_output=True)
                self.assertEqual(result.returncode, 92, result.stdout + result.stderr)
            network = root / 'network'
            network.mkdir()
            (network / 'peer0.pid').write_text('invalid')
            result = subprocess.run(command + ['--isolated'], env=env, text=True, capture_output=True)
            self.assertNotEqual(result.returncode, 0)
            self.assertIn('isolated localnet output must be new', result.stderr)
            self.assertEqual((network / 'peer0.pid').read_text(), 'invalid')


if __name__ == '__main__':
    unittest.main()
