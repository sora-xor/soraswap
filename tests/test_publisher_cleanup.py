# SPDX-License-Identifier: Apache-2.0
"""Offline zsh cleanup tests with real owned files and synthetic CLI replies."""
import binascii
import json
import os
from pathlib import Path
import shutil
import stat
import subprocess
import sys
import tempfile
import tomllib
import unittest

from test_manifest_signing import KEY, publisher_blocks as manifest_blocks
from test_publisher_token import SCRIPTS, TOKEN, publisher_blocks as binding_blocks


SIGNER = "trader-api-publisher-key"
STDERR = "sorafs-stderr"
BINDING = "soracloud-config-set-stderr"
CREDENTIAL = "trader-api-token"
CLI_CONFIG = "cli-config"
OUT = "PublisherStdoutMarker"
ERR = "PublisherStderrMarker"
WARNING = "could not confirm private file cleanup"


def program(route):
    if route == "binding":
        # Check both variables as well as the public report before the EXIT trap.
        return binding_blocks() + r'''
if [[ "$TARGET" == cli-config && -z "$ECHO_CREDENTIAL" ]]; then
  [[ -n "$config_set_output_raw" && -n "$config_set_stderr_raw" ]]
elif [[ "$config_set_status" == failed ]]; then
  [[ -z "$config_set_output_raw" && -z "$config_set_stderr_raw" ]]
fi
'''
    if route == "manifest":
        return manifest_blocks()
    # Exercise raw mode in the same command substitution as manifest build.
    # Return even partial captured output to the test so a leak is observable.
    source = (SCRIPTS / "publish_trader_api_bundle.sh").read_text()
    start = 'manifest_build_summary_raw="$(run_sorafs_cli_raw_stdout manifest build'
    build = source[source.index(start):source.index('\nif [[ ! -s "$manifest_path" || ! -s "$manifest_json_path"')]
    script = manifest_blocks()
    return script[:script.index('publisher_private_key_file="$(soraswap_config_private_key_temp_file')] + r'''
car_summary_path="$HOME/car"
manifest_json_path="$HOME/manifest.json"
retention_epoch=10
rc=0
''' + build + r''' || rc=$?
builtin printf '%s' "$manifest_build_summary_raw"
exit "$rc"
'''


# Intercept only the requested staging, read or owned unlink. All successful unlinks
# and the replacement refusal go through secure_client_config.py itself.
PROBE = r'''
import json, os, stat, sys, tomllib
from pathlib import Path

home = Path(os.environ["HOME"])
directory = Path(os.environ["TMPDIR"])
cmd = Path(sys.argv[0]).name
args = sys.argv[1:]
target, fault = os.environ["TARGET"], os.environ["FAULT"]

def event(name, path=None):
    with (home / "events").open("a") as stream:
        print(json.dumps([name, str(path) if path else None]), file=stream)

def family(path):
    assert path.parent == directory
    return path.name.split(".", 1)[0].removeprefix("soraswap-")

def private_content(path):
    info = path.lstat()
    assert stat.S_ISREG(info.st_mode) and stat.S_IMODE(info.st_mode) == 0o600
    assert info.st_nlink == 1 and info.st_uid == os.geteuid()
    assert path.name.endswith(f".d{info.st_dev}.i{info.st_ino}")
    return path.read_bytes()

if cmd == "python3":
    if (args[0].endswith("secure_client_config.py") and "write-secret" in args
            and "--family" in args and args[args.index("--family") + 1] == os.environ["ABORT_FAMILY"]):
        # Observe the real credential before the diagnostic file fails to open.
        staged, = directory.iterdir()
        assert family(staged) == target
        secret = key if target == "trader-api-publisher-key" else token
        assert private_content(staged) == (secret + "\n").encode()
        event("abort", staged)
        # Only this helper sees a regular file in place of its staging directory.
        os.environ["TMPDIR"] = str(home / "local.toml")
    if target == "cli-config" and args[0].endswith("secure_client_config.py") and "assert-output-clean" in args:
        assert Path(args[args.index("--config") + 1]) == home / "local.toml"
        token_path = Path(args[args.index("--secret-file") + 1])
        assert private_content(token_path) == (token + "\n").encode()
        event("scan", token_path)
    if args[0].endswith("secure_client_config.py") and "unlink-owned" in args:
        path = Path(args[args.index("--path") + 1])
        name = family(path)
        event("unlink-" + name, path)
        if target == name and fault in {"once", "persistent", "replace"}:
            first = home / "first"
            if not first.exists():
                first.touch()
                if fault == "replace":
                    # A different, equally private inode at the recorded name.
                    # Both files exist together before the atomic replacement.
                    replacement = directory / "replacement"
                    replacement.write_bytes(b"unrelated synthetic file")
                    replacement.chmod(0o600)
                    os.replace(replacement, path)
                sys.exit(18)
            if fault == "persistent":
                sys.exit(18)
    os.execv(python, [python, *args])

if cmd == "cat":
    if args and Path(args[-1]).parent == directory:
        path = Path(args[-1])
        name = family(path)
        event("read-" + name, path)
        if target == name and fault == "read":
            # Deliver some of the real diagnostic bytes before the read fails.
            data = path.read_bytes()
            assert err.encode() in data
            event("partial", path)
            sys.stdout.buffer.write(data[:data.index(err.encode()) + len(err)])
            sys.exit(19)
    os.execv(cat, [cat, *args])

if cmd == "fake-iroha":
    assert args[5:8] == ["soracloud", "service", "config-set"]
    assert not any(secret in value for value in [*args, *os.environ.values()] for secret in (key, token))
    config_path = Path(args[args.index("--config") + 1])
    assert family(config_path) == "cli-config"
    assert tomllib.loads(private_content(config_path).decode())["account"]["private_key"] == key
    event("use-config", config_path)
    token_path = Path(args[args.index("--api-token-file") + 1])
    assert private_content(token_path) == (token + "\n").encode()
    event("binding", token_path)
    if os.environ["ECHO_CREDENTIAL"] == "key":
        out += key
    elif os.environ["ECHO_CREDENTIAL"] == "token":
        err += token
elif args[:2] == ["manifest", "submit"]:
    key_path = Path(next(arg.split("=", 1)[1] for arg in args if arg.startswith("--private-key-file=")))
    assert key_path.read_bytes() == (key + "\n").encode()
    event("manifest", key_path)
else:
    assert args[:2] == ["manifest", "build"]
    event("raw")

print(json.dumps({"message": out}))
print(err + " remainder", file=sys.stderr)
if fault == "cli":
    sys.exit(17)
'''


class PublisherCleanup(unittest.TestCase):
    def exercise(self, route, target, fault, *, abort=False, echo=""):
        with tempfile.TemporaryDirectory(prefix="offline cleanup ") as temp:
            home = Path(temp).resolve()
            staging = home / "staged files=private"
            staging.mkdir(mode=0o700)
            tools = home / "bin"
            tools.mkdir()
            for command in ("jq", "perl"):
                (tools / command).symlink_to(shutil.which(command))
            probe = tools / "probe"
            probe.write_text(
                f"#!{sys.executable}\npython = {sys.executable!r}\ncat = {shutil.which('cat')!r}\n"
                f"key = {KEY!r}\ntoken = {TOKEN!r}\nout = {OUT!r}\nerr = {ERR!r}\n" + PROBE
            )
            probe.chmod(0o700)
            for command in ("python3", "cat", "fake-iroha"):
                (tools / command).symlink_to(probe)
            network = "hash:" + "1" * 64
            checksum = binascii.crc_hqx(network.encode(), 0xffff)
            config = home / "local.toml"
            config.write_text(
                f'chain = "offline"\nnetwork_id = "{network}#{checksum:04X}"\n'
                'torii_url = "https://offline.invalid/"\n[account]\n'
                f'public_key = "local-public"\nprivate_key = "{KEY}"\n'
            )
            config.chmod(0o600)
            (home / "binding.json").write_text("{}")
            script = home / "isolated.zsh"
            script.write_text(program(route))
            diagnostic = BINDING if route == "binding" else STDERR
            env = {
                "HOME": str(home), "PATH": str(tools), "TMPDIR": str(staging),
                "PYTHONDONTWRITEBYTECODE": "1", "PYTHONNOUSERSITE": "1",
                "SORASWAP_ROOT": str(home), "SORASWAP_IROHA_ROOT": str(home),
                "SCRIPTS": str(SCRIPTS), "SORASWAP_SCRIPT_DIR": str(SCRIPTS),
                "SORASWAP_SORAFS_CLI_BIN": str(probe), "CASE": "cleanup",
                "TARGET": target, "FAULT": fault,
                "ABORT_FAMILY": diagnostic if abort else "",
                "ECHO_CREDENTIAL": echo,
            }
            if route == "binding":
                env.update(SORASWAP_TORII_API_TOKEN=TOKEN, SORASWAP_PUBLISH_TRADER_API_BINDING="1",
                           SORASWAP_TRADER_API_SERVICE_NAME="offline")
            result = subprocess.run(["/bin/zsh", "-fxa", script], env=env, cwd=home,
                                    text=True, capture_output=True, timeout=25)
            output = result.stdout + result.stderr
            self.assertNotIn(KEY[6:], output)
            self.assertNotIn("BindingSentinel", output)
            self.assertTrue((home / "events").is_file(), result.stderr)
            events = [json.loads(row) for row in (home / "events").read_text().splitlines()]

            def paths(name):
                return [path for op, path in events if op == name]

            if abort:
                self.assertEqual([op for op, _ in events], ["abort", "unlink-" + target, "unlink-" + target])
            else:
                self.assertEqual(len(paths(route)), 1, result.stderr)
            if target == CLI_CONFIG:
                self.assertEqual([op for op, _ in events], [
                    "use-config", "binding", "unlink-" + CLI_CONFIG, "unlink-" + CLI_CONFIG,
                    "read-" + BINDING, "unlink-" + BINDING, "scan", "unlink-" + CREDENTIAL,
                ])
                self.assertEqual(paths("scan"), paths("binding"))
            if fault == "read":
                self.assertEqual(paths("partial"), paths("read-" + diagnostic))
            originals = {} if abort else {diagnostic: "read-" + diagnostic}
            if route != "raw":
                originals[SIGNER if route == "manifest" else CREDENTIAL] = "abort" if abort else route
            if route == "binding" and not abort:
                originals[CLI_CONFIG] = "use-config"
            for name, event in originals.items():
                attempts = paths("unlink-" + name)
                retry = name == target and fault in ("once", "persistent", "replace")
                self.assertEqual(len(attempts), 2 if retry else 1, events)
                original = paths(event)
                self.assertEqual(len(original), 1, events)
                self.assertEqual(attempts, original * len(attempts), events)

            if fault in ("persistent", "replace"):
                retained, = staging.iterdir()
                self.assertEqual(str(retained), paths("unlink-" + target)[0])
                info = retained.lstat()
                self.assertTrue(stat.S_ISREG(info.st_mode))
                self.assertEqual((stat.S_IMODE(info.st_mode), info.st_nlink, info.st_uid),
                                 (0o600, 1, os.geteuid()))
                expected = retained.name.endswith(f".d{info.st_dev}.i{info.st_ino}")
                self.assertEqual(expected, fault == "persistent")
                if fault == "replace":
                    self.assertIn("refusing to unlink a replaced", output)
                    self.assertEqual(retained.read_bytes(), b"unrelated synthetic file")
                elif target == CLI_CONFIG:
                    self.assertEqual(tomllib.loads(retained.read_text())["account"]["private_key"], KEY)
                elif target == SIGNER:
                    self.assertEqual(retained.read_bytes(), (KEY + "\n").encode())
                elif target == CREDENTIAL:
                    self.assertEqual(retained.read_bytes(), (TOKEN + "\n").encode())
            else:
                self.assertEqual(list(staging.iterdir()), [], events)
            if abort or echo or (target not in (SIGNER, CLI_CONFIG) and fault != "ok"):
                self.assertNotIn(OUT, output)
                self.assertNotIn(ERR, output)
            if abort:
                self.assertNotEqual(result.returncode, 0, result.stderr)
                self.assertEqual(result.stdout, "")
                self.assertEqual(WARNING in result.stderr, fault == "persistent")
            elif route == "binding":
                self.assertEqual(result.returncode, 0, result.stderr)
                status, raw = result.stdout.split("\n", 1)
                self.assertEqual(status, "failed")
                report = json.loads(raw)
                if target == CLI_CONFIG and not echo:
                    self.assertEqual(report["status"], "failed")
                    self.assertEqual(json.loads(report["output"]), {"message": OUT})
                    self.assertIn(ERR, report["stderr"])
                    self.assertEqual(WARNING in report["stderr"], fault in ("persistent", "replace"))
                else:
                    self.assertEqual(report, {"status": "failed", "output": "", "stderr": ""})
                    if echo:
                        self.assertIn("credential echo was suppressed", result.stderr)
            else:
                self.assertEqual(result.returncode == 0, fault == "ok", result.stderr)
                self.assertEqual(bool(paths("wait")), route == "manifest" and fault == "ok", events)
                if route == "raw" and fault == "ok":
                    self.assertEqual(json.loads(result.stdout), {"message": OUT})
                    self.assertIn(ERR, result.stderr)
                else:
                    self.assertEqual(result.stdout, "")

    def test_abort_after_staging_retries_credential_cleanup_without_advancing(self):
        for route, target in (("binding", CREDENTIAL), ("manifest", SIGNER)):
            for fault in ("once", "persistent"):
                with self.subTest(route=route, fault=fault):
                    self.exercise(route, target, fault, abort=True)

    def test_manifest_cleanup_blocks_wait_and_retries_only_failed_unlink(self):
        for fault in ("ok", "cli", "once", "persistent"):
            with self.subTest(fault=fault):
                self.exercise("manifest", SIGNER, fault)

    def test_manifest_retry_preserves_replacement(self):
        self.exercise("manifest", SIGNER, "replace")

    def test_submit_suppresses_diagnostics_and_releases_key(self):
        for fault in ("read", "once"):
            with self.subTest(fault=fault):
                self.exercise("manifest", STDERR, fault)

    def test_raw_command_substitution_owns_its_cleanup(self):
        for fault in ("ok", "read", "once", "persistent"):
            with self.subTest(fault=fault):
                self.exercise("raw", STDERR, fault)

    def test_binding_suppresses_both_channels(self):
        for target, fault in ((BINDING, "read"), (BINDING, "once"), (BINDING, "persistent"),
                              (CREDENTIAL, "once"), (CREDENTIAL, "persistent")):
            with self.subTest(target=target, fault=fault):
                self.exercise("binding", target, fault)

    def test_binding_cli_config_cleanup_precedes_scan_and_token_cleanup(self):
        for fault in ("once", "persistent", "replace"):
            with self.subTest(fault=fault):
                self.exercise("binding", CLI_CONFIG, fault)
        for echo in ("key", "token"):
            with self.subTest(echo=echo):
                self.exercise("binding", CLI_CONFIG, "once", echo=echo)
