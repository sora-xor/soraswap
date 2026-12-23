# SPDX-License-Identifier: Apache-2.0
"""Offline checks of the publisher and its SoraFS private-key file route."""
import binascii
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
import check_manifest_signing as proof


class ManifestSource(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        configured = os.environ.get("SORASWAP_IROHA_ROOT")
        iroha = Path(configured) if configured else next(
            (p / "iroha" for p in ROOT.parents if (p / "iroha/Cargo.toml").is_file()), None)
        if iroha is None:
            raise unittest.SkipTest("manifest source checks require an Iroha workspace")
        cls.src = proof.sources(iroha)
        proof.check(cls.src)

    def mutations(self, changes):
        for name, old, new in changes:
            with self.subTest(source=name, original=old):
                self.assertIn(old, self.src[name])
                changed = self.src[name].replace(old, new)
                with self.assertRaises(ValueError):
                    proof.check({**self.src, name: changed})

    def test_publisher(self):
        self.mutations([
            ("publisher", 'unsetopt xtrace allexport', 'setopt xtrace allexport'),
            ("publisher", '--private-key-file="$publisher_private_key_file"', '--private-key="$key"'),
            ("publisher", '"${file_path:A}" != "$file_path"', '1 == 0'),
            ("publisher", 'soraswap_assert_client_output_clean "$config"', 'true'),
            ("publisher", '(( cleanup_status == 0 )) || return 1', 'true'),
            ("publisher", '(( publisher_submit_status == 0 )) || exit 1', 'true'),
            ("publisher", '.manifest.status.state == "approved"', 'true'),
            ("publisher", 'and .torii_response == $response', ''),
            ("common", 'private-key-file \\\n      --config "$config"', 'other'),
            ("common", 'secret_args+=(--secret-file "$secret_file")', 'true'),
            ("common", 'network_id_from_config() {', 'network_id_from_config() { return 0'),
            ("client", r'(private_key + "\n").encode("utf-8")', 'b""'),
            ("client", 'if identity(opened) != identity(after):', 'if False:'),
            ("client", 'secret_files=args.secret_file, protect_prefixes=True', 'secret_files=[]'),
        ])

    def test_submit(self):
        self.mutations([
            ("cli", '"submit" => manifest_submit(args.collect())', '"submit" => Ok(())'),
            ("cli", ".split_once('=')", ".rsplit_once('=')"),
            ("cli", '(None, Some(path)) => load_private_key_from_file(&path)?', '_ => other'),
            ("cli", 'parse_private_key_inline(&contents)', 'other()'),
            ("cli", 'PrivateKey::from_str(trimmed)', 'other()'),
            ("cli", 'reqwest::redirect::Policy::none()', 'other()'),
            ("cli", 'RegisterPinManifest::new(manifest_payload, alias, successor_of)', 'other()'),
            ("cli", 'transaction.payload().clone()', 'other()'),
            ("cli", 'send_pin_registration(request, &transaction)', 'Ok(other)'),
            ("cli", '.join("v1/sorafs/pin/register")', '.join("elsewhere")'),
            ("cli", 'let body_bytes = transaction.encode_versioned();', 'let body_bytes = vec![];'),
            ("cli", '.body(body_bytes)', '.body(other)'),
        ])

    def test_authority_and_fee(self):
        self.mutations([
            ("publication", 'endpoint(base, "v1/fees/quote")', 'other()'),
            ("publication", 'message.extend_from_slice(network.as_bytes());', ''),
            ("publication", 'quote.validate_for_draft(&payload)', 'Ok(())'),
            ("publication", 'payload.fee_payment = quote.intent;', ''),
            ("publication", 'builder.try_sign(private_key)', 'builder.try_sign(other)'),
            ("quote", 'if account == authority', 'if true'),
            ("quote", 'component.asset_definition_id == limit.asset_definition_id()', 'true'),
            ("quote", 'pub max_amount: Quantity,', 'pub max_amount: u64,'),
            ("signed", 'pub enum FeeChargeKind {', 'pub enum OtherKind {'),
            ("signed", 'pub const fn kind(&self) -> FeeChargeKind', 'pub const fn kind(&self) -> OtherKind'),
            ("signed", 'same_payer && self.gas_limit() == other.gas_limit()', 'true'),
            ("signed", 'SignatureOf::try_new(private_key, payload)', 'other()'),
            ("signed", 'payload.authority.bind_signer_key(&derived)', 'Ok(())'),
            ("builder", 'Self::validate_payload(&payload, TransactionConstruction::Ordinary)?;', ''),
            ("binding", 'class != AccountClass::SingleKey', 'false'),
            ("witness", 'committed == *account.id_bytes()', 'true'),
        ])


KEY = "802620" + "A5" * 32  # synthetic bytes, never used for signing


def publisher_blocks():
    publisher = (ROOT / "scripts/publish_trader_api_bundle.sh").read_text()
    # Only local staging, the actual checked wrapper, the submission block
    # and its visibility gate run. Both network executables are replaced.
    return (
        publisher[:publisher.index("\nsource ")]
        + r'''
source "$SCRIPTS/common.sh"
config="$HOME/local.toml"
torii_base="https://offline.invalid"
manifest_path="$HOME/published manifest"
manifest_digest_hex="0011aa"
manifest_network_id="offline-network"
manifest_network_prefix=369
SORASWAP_AUTHORITY="offline-authority"
plan_path="$HOME/chunk plan"
registry_submit_summary_path="$HOME/summary"
registry_submit_response_path="$HOME/response"
registry_visibility_path="$HOME/record"
registry_visibility_attempts_path="$HOME/attempts"
registry_visibility_body_path="$HOME/body"
registry_visibility_error_path="$HOME/error"
registry_visibility_attempt_count=1
soraswap_curl_for_config() {
  print -r -- '["wait", null]' >> "$HOME/events"
  [[ -z "$publisher_private_key_file" ]] || return 1
  print -r -- "$argv[-1]" > "$HOME/wait"
  local digest="$manifest_digest_hex"
  [[ "$CASE" != mismatch ]] || digest="0000"
  printf '{"manifest":{"digest_hex":"%s","status":{"state":"approved"}}}\n' "$digest" > "$4"
  print 200
}
'''
        + proof.span(publisher, 'trader_api_report_tmp_dir=""\npublisher_private_key_file=', "contracts_snapshot_json=")
        + proof.span(publisher, "ensure_sorafs_cli_bin() {", "content_cid_from_hex() {")
        + proof.span(publisher, "wait_for_trader_api_paid_pin_record() {", "routes_json=")
        + r'''
if [[ "$CASE" == refuse ]]; then
  for arg in --api-token --api-token=placeholder --private-key --private-key=placeholder \
     --private-key-file= --private-key-file=relative --private-key-file="$HOME/./local.toml"; do
    if run_sorafs_cli_redacted manifest submit "$arg"; then exit 2; fi
  done
  exit 0
fi
'''
        + proof.span(publisher, 'publisher_private_key_file="$(soraswap_config_private_key_temp_file',
                     'if ! registry_submit_response_json=')
    )


# Record only operation names and paths. No config or output bytes are logged.
PROBE = r'''
import json, os, stat, sys
from pathlib import Path

home = Path(os.environ["HOME"])
args = sys.argv[1:]
mode = os.environ["CASE"]
def event(name, data=None):
    with (home / "events").open("a") as stream:
        print(json.dumps([name, data]), file=stream)

if any(key[6:] in value for value in [*args, *os.environ.values()]):
    event("unexpected-seed")
    sys.exit(2)

if Path(sys.argv[0]).name == "python3":
    if args[0].endswith("/secure_client_config.py"):
        op = args[args.index("--taira-discriminant") + 2]
        if op == "unlink-owned":
            path = Path(args[args.index("--path") + 1])
            kind = "stderr" if path.name.startswith("soraswap-sorafs-stderr.") else "key"
            event("unlink-" + kind, str(path))
            if mode == "refuse-" + kind:
                sys.exit(1)
        elif op == "assert-output-clean":
            event("scan", args[args.index("--secret-file") + 1])
        else:
            event(op)
            if mode == "fail-" + op:
                sys.exit(1)
    os.execv(python, [python, *args])

event("submit", args)
file_arg, = (arg for arg in args if arg.startswith("--private-key-file="))
path = Path(file_arg.split("=", 1)[1])
metadata = path.lstat()
assert path.parent == Path(os.environ["TMPDIR"])
assert stat.S_ISREG(metadata.st_mode) and stat.S_IMODE(metadata.st_mode) == 0o600
assert metadata.st_uid == os.geteuid() and metadata.st_nlink == 1
assert path.name.endswith(f".d{metadata.st_dev}.i{metadata.st_ino}")
assert path.read_bytes() == (key + "\n").encode()
event("file-checked")
if mode == "echo-stdout":
    print(key)
elif mode == "echo-stderr":
    print(key, file=sys.stderr)
elif mode == "exit":
    print("unknown option --private-key-file", file=sys.stderr)
    sys.exit(17)
else:
    print('{"status":202}')
'''


class ManifestHandoff(unittest.TestCase):
    def run_case(self, mode):
        with tempfile.TemporaryDirectory() as directory:
            home = Path(directory).resolve()
            work = home / "staged files=private"
            work.mkdir(mode=0o700)
            tools = home / "bin"
            tools.mkdir()
            # No curl, cargo, iroha or real SoraFS CLI is on PATH.
            for name in ("cat", "jq", "perl"):
                (tools / name).symlink_to(shutil.which(name))
            probe = tools / "recorder"
            probe.write_text(f"#!{sys.executable}\npython = {sys.executable!r}\nkey = {KEY!r}\n" + PROBE)
            probe.chmod(0o700)
            (tools / "python3").symlink_to(probe)
            network = "hash:" + "1" * 64
            checksum = binascii.crc_hqx(network.encode(), 0xffff)
            config = home / "local.toml"
            config.write_text(
                f'chain = "offline"\nnetwork_id = "{network}#{checksum:04X}"\n'
                'torii_url = "https://offline.invalid/"\n[account]\n'
                f'public_key = "local-public"\nprivate_key = "{KEY}"\n'
            )
            config.chmod(0o600)
            script = home / "isolated.zsh"
            script.write_text(publisher_blocks())
            env = {
                "HOME": str(home), "PATH": str(tools), "TMPDIR": str(work),
                "PYTHONDONTWRITEBYTECODE": "1", "PYTHONNOUSERSITE": "1",
                "SORASWAP_ROOT": str(home), "SORASWAP_IROHA_ROOT": str(home),
                "SCRIPTS": str(ROOT / "scripts"), "CASE": mode,
                "SORASWAP_SORAFS_CLI_BIN": str(probe),
            }
            result = subprocess.run(["/bin/zsh", "-fxa", script], cwd=home, env=env,
                                    text=True, capture_output=True, timeout=25)
            self.assertNotIn(KEY[6:], result.stdout + result.stderr)
            self.assertEqual(result.stdout, "")
            events = home / "events"
            rows = [json.loads(line) for line in events.read_text().splitlines()] if events.exists() else []
            names = [row[0] for row in rows]
            wait = home / "wait"
            self.assertEqual(result.returncode == 0, mode in ("success", "refuse"), result.stderr)
            self.assertEqual(wait.exists(), mode in ("success", "mismatch"), result.stderr)
            if wait.exists():
                self.assertEqual(wait.read_text(), "https://offline.invalid/v1/sorafs/pin/0011aa\n")
            if mode.startswith("refuse-"):
                retained, = work.iterdir()
                self.assertEqual(str(retained), dict(rows)[mode.replace("refuse-", "unlink-")])
            else:
                self.assertEqual(list(work.iterdir()), [])
            if mode == "refuse":
                self.assertEqual(names, [])
                self.assertEqual(result.stderr.count("refusing inline secret"), 4)
                self.assertEqual(result.stderr.count("refusing a non-canonical"), 3)
                return
            if mode.startswith("fail-"):
                expected = ["private-key-file"]
                if mode == "fail-write-secret":
                    expected.extend(["write-secret", "unlink-key"])
                self.assertEqual(names, expected)
                return
            expected = ["private-key-file", "write-secret", "submit", "file-checked", "unlink-stderr"]
            if mode == "refuse-stderr":
                expected.append("unlink-stderr")
            else:
                expected.append("scan")
            expected.append("unlink-key")
            if mode == "refuse-key":
                expected.append("unlink-key")
            if wait.exists():
                expected.append("wait")
            self.assertEqual(names, expected, result.stderr)
            calls = dict(rows)
            key_file = calls["unlink-key"]
            if "scan" in calls:
                self.assertEqual(calls["scan"], key_file)
            self.assertEqual(calls["submit"], [
                "manifest", "submit", f"--manifest={home}/published manifest",
                "--torii-url=https://offline.invalid", "--network-id=offline-network",
                "--network-prefix=369", f"--chunk-plan={home}/chunk plan",
                "--authority=offline-authority", f"--private-key-file={key_file}",
                f"--summary-out={home}/summary", f"--response-out={home}/response",
            ])
            if mode.startswith("echo-"):
                self.assertIn("credential echo was suppressed", result.stderr)
            if mode == "exit":
                self.assertIn("refusing inline private key fallback", result.stderr)
            if mode == "mismatch":
                self.assertIn("was not visible", result.stderr)

    def test_wait_only_after_success(self):
        for mode in ("success", "mismatch", "exit", "echo-stdout", "echo-stderr"):
            with self.subTest(mode=mode):
                self.run_case(mode)

    def test_staging_and_cleanup_failures(self):
        for mode in ("fail-private-key-file", "fail-write-secret", "refuse-stderr", "refuse-key"):
            with self.subTest(mode=mode):
                self.run_case(mode)

    def test_rejected_arguments_never_launch(self):
        self.run_case("refuse")
