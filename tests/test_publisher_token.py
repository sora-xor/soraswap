# SPDX-License-Identifier: Apache-2.0
"""Offline conformance of the publisher's actual zsh credential handoff."""
import binascii
import hashlib
import json
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import unittest


SCRIPTS = Path(__file__).resolve().parents[1] / "scripts"
TOKEN = "aBindingSentinel!$#%&'()*+,-./:;=?@[]^_{|}~"
INHERITED = "PreviousBindingValue"
KEY = "LocalSignerSentinel"


def publisher_blocks():
    source = (SCRIPTS / "publish_trader_api_bundle.sh").read_text()

    def block(start, stop):
        i = source.index("\n" + start)
        return source[i:source.index("\n" + stop, i + 1)]

    # No release preparation, network probes, uploads or evidence writes.
    return (
        source[:source.index("\nsource ")]
        + r'''
source "$SORASWAP_SCRIPT_DIR/common.sh"
ensure_iroha_cli_bin() { SORASWAP_ACTIVE_IROHA_CLI_BIN="$HOME/bin/fake-iroha" }
config="$HOME/local.toml"
torii_base="https://offline.invalid"
binding_path="$HOME/binding.json"
'''
        + block("binding_publish=", "soraswap_require_positive_integer_setting")
        + block('trader_api_report_tmp_dir=""', "contracts_snapshot_json=")
        + block("config_set_json='null'", "cid_probe_body_path=")
        + r'''
[[ -z "$api_token_value" && -z "$api_token_file" && -z "$config_set_stderr_file" ]]
builtin printf '%s\n%s\n' "$config_set_status" "$config_set_json"
'''
    )


# PATH contains only these probes. They log no environment values or secret
# bytes. Each ordinary tool is then replaced by its real local executable.
PROBE = r'''
import hashlib, json, os, stat, subprocess, sys, tomllib
from pathlib import Path

cmd = Path(sys.argv[0]).name
args = sys.argv[1:]
home = Path(os.environ["HOME"])
mode = os.environ["CASE"]
event = {"command": cmd}
forbidden = {"api_token_value", "SORASWAP_TORII_API_TOKEN", "config_set_output_raw", "config_set_stderr_raw"}
event["exports"] = sorted(forbidden.intersection(os.environ))
event["leaked"] = any(marker in value for value in [*args, *os.environ.values()] for marker in markers)

def record():
    with (home / "events").open("a") as log:
        print(json.dumps(event), file=log)

if cmd != "fake-iroha":
    if cmd == "python3" and args[0].endswith("secure_client_config.py"):
        event["op"] = args[args.index("--taira-discriminant") + 2]
        if "--family" in args:
            family = args[args.index("--family") + 1]
            event["family"] = family
            if mode == "fail-" + family:
                # An existing regular file cannot serve as the staging directory.
                os.environ["TMPDIR"] = str(home / "local.toml")
        if "--secret-file" in args:
            event["scan"] = args[args.index("--secret-file") + 1]
    record()
    if cmd == "child":
        sys.exit(0)
    os.execv(tools[cmd], [tools[cmd], *args])

def staged(flag):
    path = Path(args[args.index(flag) + 1])
    info = path.lstat()
    assert path.parent == Path(os.environ["TMPDIR"])
    assert stat.S_ISREG(info.st_mode) and stat.S_IMODE(info.st_mode) == 0o600
    assert info.st_nlink == 1 and info.st_uid == os.geteuid()
    assert path.name.endswith(f".d{info.st_dev}.i{info.st_ino}")
    return path.read_bytes()

event["args"] = [] if event["leaked"] else args
config = tomllib.loads(staged("--config").decode())
event["signer"] = config["account"]["private_key"] == markers[-1]
if "--api-token-file" in args:
    wire = staged("--api-token-file")
    event["digest"] = hashlib.sha256(wire).hexdigest()
    token = wire.removesuffix(b"\n").decode("ascii")
record()
subprocess.run(["child"], check=True)
if "echo" in mode:
    reply = json.dumps({"message": token})
    if "escaped" in mode:
        reply = reply.replace(token, r"\u0061" + token[1:])
    if mode.endswith("stdout"):
        print(reply)
        sys.exit(0)
    print('{"ok":true}')
    print(reply, file=sys.stderr)
    sys.exit(17)
print('{"ok":true,"password":"ordinary-redaction-control"}')
'''


class PublisherToken(unittest.TestCase):
    def run_blocks(self, mode, token=TOKEN, *, publish=True, stage_failure=False):
        with tempfile.TemporaryDirectory() as tmp:
            home = Path(tmp).resolve()
            work = home / "staged files"
            work.mkdir(mode=0o700)
            bin_dir = home / "bin"
            bin_dir.mkdir()
            tools = {name: shutil.which(name) for name in ("jq", "cat", "perl")}
            self.assertTrue(all(tools.values()), tools)
            tools["python3"] = sys.executable
            probe = bin_dir / "probe"
            markers = ("BindingSentinel", INHERITED, KEY)
            probe.write_text(f"#!{sys.executable}\ntools = {tools!r}\nmarkers = {markers!r}\n" + PROBE)
            probe.chmod(0o700)
            for name in (*tools, "fake-iroha", "child"):
                (bin_dir / name).symlink_to(probe)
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
            script.write_text(publisher_blocks())
            env = {
                "PATH": str(bin_dir), "HOME": str(home), "TMPDIR": str(work),
                "PYTHONDONTWRITEBYTECODE": "1", "PYTHONNOUSERSITE": "1",
                "SORASWAP_ROOT": str(home), "SORASWAP_IROHA_ROOT": str(home),
                "SORASWAP_SCRIPT_DIR": str(SCRIPTS), "CASE": mode,
                "SORASWAP_TRADER_API_SERVICE_NAME": "offline",
                "SORASWAP_PUBLISH_TRADER_API_BINDING": str(int(publish)),
                "api_token_value": INHERITED, "config_set_output_raw": INHERITED,
                "config_set_stderr_raw": INHERITED,
            }
            if token is not None:
                env["SORASWAP_TORII_API_TOKEN"] = token
            result = subprocess.run(["/bin/zsh", "-fxa", script], env=env, cwd=home,
                                    text=True, capture_output=True, timeout=25)
            for marker in markers:
                self.assertNotIn(marker, result.stdout + result.stderr)
            self.assertIn("unsetopt xtrace allexport", result.stderr)
            self.assertEqual(list(work.iterdir()), [])
            events_path = home / "events"
            events = [json.loads(row) for row in events_path.read_text().splitlines()] if events_path.exists() else []
            for event in events:
                self.assertFalse(event["leaked"], event["command"])
                self.assertFalse(event["exports"], event["command"])
            calls = [e for e in events if e["command"] == "fake-iroha"]
            if stage_failure:
                self.assertNotEqual(result.returncode, 0)
                self.assertIn(mode.removeprefix("fail-"), [e.get("family") for e in events])
                self.assertFalse(calls)
                self.assertEqual(result.stdout, "")
                return
            self.assertEqual(result.returncode, 0, result.stderr)
            status, report = result.stdout.split("\n", 1)
            if not publish:
                self.assertFalse(events)
                self.assertEqual((status, json.loads(report)), ("skipped", None))
                return
            self.assertEqual(len(calls), 1, result.stderr)
            call = calls[0]
            self.assertTrue(call["signer"])
            self.assertEqual(sum(e["command"] == "child" for e in events), 1)
            args = call["args"]
            self.assertEqual(args[:4], ["--machine", "--output-format", "json", "--config"])
            self.assertEqual(args[5:16], [
                "soracloud", "service", "config-set", "--service-name", "offline",
                "--config-name", "torii/app_api_binding", "--value-file", str(home / "binding.json"),
                "--torii-url", "https://offline.invalid",
            ])
            scans = [e.get("scan") for e in events if e.get("op") == "assert-output-clean"]
            if token:
                self.assertEqual(args[16:-1], ["--api-token-file"])
                self.assertEqual(call["digest"], hashlib.sha256((token + "\n").encode()).hexdigest())
                self.assertEqual(scans, [args[-1]])
                self.assertFalse(Path(args[-1]).exists())
            else:
                self.assertFalse(args[16:])
                self.assertNotIn("trader-api-token", [e.get("family") for e in events])
                self.assertEqual(scans, [None])
            if "echo" in mode:
                self.assertIn("credential echo was suppressed", result.stderr)
                self.assertEqual(status, "failed")
                self.assertEqual(json.loads(report), {"status": "failed", "output": "", "stderr": ""})
            else:
                self.assertEqual(status, "completed")
                self.assertEqual(json.loads(report), {"ok": True, "password": "[redacted]"})

    def test_private_file_only_with_inherited_trace_and_export(self):
        self.run_blocks("success")

    def test_production_entry_needs_no_process_before_token_scrub(self):
        with tempfile.TemporaryDirectory(prefix="publisher entry ") as directory:
            home = Path(directory)
            wrapper = "publish_production_trader_api_bundle.sh"
            shutil.copyfile(SCRIPTS / wrapper, home / wrapper)
            # With an empty tool directory even dirname cannot be executed.
            # Only load the token-handling prefix in the disposable fixture.
            main = "publish_trader_api_bundle.sh"
            startup = (SCRIPTS / main).read_text().partition("\nsource ")[0]
            (home / main).write_text(startup + r'''
[[ "$SORASWAP_PUBLIC_ENV" == production && -n "$api_token_value" ]]
[[ -z ${SORASWAP_TORII_API_TOKEN+x} ]]
builtin print -r -- scrubbed
''')
            result = subprocess.run(["/bin/zsh", "-fxa", "./" + wrapper], cwd=home,
                                    env={"PATH": directory, "SORASWAP_TORII_API_TOKEN": TOKEN},
                                    capture_output=True, text=True, timeout=10)
            self.assertNotIn("BindingSentinel", result.stdout + result.stderr)
            self.assertEqual(result.returncode, 0, result.stderr)
            self.assertEqual(result.stdout, "scrubbed\n")

    def test_no_token_or_disabled_binding(self):
        for value in (None, ""):
            with self.subTest(value=value):
                self.run_blocks("anonymous", value)
        self.run_blocks("disabled", publish=False)

    def test_raw_and_escaped_echo_clear_both_report_channels(self):
        for encoding in ("raw", "escaped"):
            for channel in ("stdout", "stderr"):
                with self.subTest(encoding=encoding, channel=channel):
                    self.run_blocks(f"echo-{encoding}-{channel}")

    def test_failed_staging_cannot_send_or_fall_back(self):
        for family in ("trader-api-token", "soracloud-config-set-stderr"):
            with self.subTest(family=family):
                self.run_blocks("fail-" + family, stage_failure=True)
