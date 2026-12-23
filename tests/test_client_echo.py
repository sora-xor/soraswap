"""Differential tests for the CLI byte filter, using synthetic credentials only."""
import ast
import base64
import io
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch
from urllib.parse import quote

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
import check_client_echo as proof
import secure_client_config as config
from lean_test_support import build_lean_modules


def variants(text):
    return [text, json.dumps(text, ensure_ascii=True)[1:-1], quote(text, safe=""),
            base64.b64encode(text.encode()).decode("ascii")]


def scan_cli(directory, parts, *files, account=None):
    """Exercise the CLI parser, token reader and filter with a synthetic account."""
    argv = ["tool", "--repo-root", directory, "--taira-chain-id", "fixture",
            "--taira-network-id", "fixture", "--taira-discriminant", "991",
            "assert-output-clean", "--config", "unused"]
    for path in files:
        argv.extend(["--secret-file", path])
    data = {"account": account if account is not None else {}}
    with (io.TextIOWrapper(io.BytesIO(b"".join(parts))) as stdin,
          patch.object(sys, "stdin", stdin), patch.object(sys, "argv", argv),
          patch.object(config, "load_config", return_value=(data, None, {}))):
        return config.main()


def lean_codec(tokens):
    """Supply the existing string codecs without precomputing any seed forms."""
    def table(n):
        entries = ", ".join(
            f"({json.dumps(s, ensure_ascii=False)}, {json.dumps(variants(s)[n], ensure_ascii=False)})"
            for s in dict.fromkeys(tokens)
        )
        return f'(fun s => ([{entries}].lookup s).getD "")'

    return "⟨" + ", ".join(table(i) for i in (1, 2, 3)) + "⟩"


def evaluate(program):
    build_lean_modules("SoraSwap.SeedScreen", "SoraSwap.OutputEscapes")
    result = subprocess.run(["lake", "env", "lean", "-DwarningAsError=true", "--stdin"],
                            cwd=ROOT / "formal", input=program, text=True, capture_output=True)
    if result.returncode:
        raise AssertionError(result.stdout + result.stderr)
    return json.loads(result.stdout)


class ClientEcho(unittest.TestCase):
    def test_cli_fresh_start(self):
        with tempfile.TemporaryDirectory() as folder:
            account = {"private_key": "802620" + (b"u0041" + b"A" * 27).hex()}
            raw = br"\u0041\u0041" + b"A" * 26
            self.assertEqual(0, scan_cli(folder, [raw[:-1]], account=account))
            with self.assertRaises(config.ConfigError):
                scan_cli(folder, [raw], account=account)

    def test_auth_descriptor_exact_bytes(self):
        profiles = [None, ("a", "b"), ("a", "bc"), ("a", "b:c"), ("使用者", "雪:🙂")]
        auths = ["none" if item is None else "some (" +
                 ", ".join(json.dumps(x, ensure_ascii=False) for x in item) + ")" for item in profiles]
        build_lean_modules("SoraSwap.CurlBinding")
        descriptors = evaluate("""import SoraSwap.CurlBinding
open SoraSwap.CurlBinding.Projection
#eval [""" + ", ".join(auths) + """].map descriptor
""")
        for profile, descriptor in zip(profiles, descriptors, strict=True):
            data = {} if profile is None else {"basic_auth": dict(zip(("web_login", "password"), profile))}
            expected = bytes(descriptor)
            self.assertEqual(expected, (config.curl_auth_directive(data) + "\n").encode("ascii"))
            with patch.object(config.os, "fdopen", return_value=io.BytesIO(expected)) as opened:
                config.check_sent_auth(data)
                opened.assert_called_once_with(3, "rb")
            for bad in [b"", expected[:-1], expected + b"x", b"\r\n", expected + expected]:
                with patch.object(config.os, "fdopen", return_value=io.BytesIO(bad)):
                    with self.assertRaises(config.ConfigError):
                        config.check_sent_auth(data)
        with patch.object(config.os, "fdopen", side_effect=OSError):
            with self.assertRaises(config.ConfigError):
                config.check_sent_auth({})
        model = proof.MODEL.with_name("CurlBinding.lean").read_text()
        for old, new in [("fd == some", "fd != some"), ("length + 1", "length"),
                         ("matched fd k.login &&", "true &&")]:
            self.assertIn(old, model)
            with self.assertRaises(ValueError):
                proof.check_curl_binding(model.replace(old, new))

    def test_sent_basic_is_bound_to_scan_before_output_replay(self):
        # Use a local curl shim. Rotate the config after consuming the original
        # directive but before the scanner opens the config a second time.
        client = """chain = "curl-binding-fixture"
network_id = "hash:32C903E5B3497E34C2B844EBFE8A39C19E6CF8F95D44C1FFB8BA9DCB42F91149#A2F0"
torii_url = "https://torii.invalid"
[account]
chain_discriminant = 991
"""
        auth = '[basic_auth]\nweb_login = "operator"\npassword = "fixture:雪"\n'
        expected = config.curl_auth_directive({"basic_auth": {"web_login": "operator",
                                                                "password": "fixture:雪"}})
        with tempfile.TemporaryDirectory() as folder:
            base = Path(folder)
            fake = base / "curl"
            fake.write_text(r"""#!/bin/zsh
set -eu
while (( $# )); do
  case "$1" in
    --config) IFS= read -r captured < "$2"; shift ;;
    -o) staged="$2"; shift ;;
  esac
  shift
done
[[ "$captured" == "$(< "$FIXTURE/expected")" ]] || exit 88
command cp "$FIXTURE/replacement" "$FIXTURE/client"
print -rn -- "staged" > "$staged"
print -rn -- "response"
print -rn -- "diagnostic" >&2
exit "$SHIM_STATUS"
""")
            fake.chmod(0o700)
            (base / "expected").write_text(expected + "\n")
            path, dest = base / "client", base / "destination"
            for replacement, status in [(auth, 0), (auth, 7), ("", 0),
                                        (auth.replace("operator", "different"), 0),
                                        (auth.replace("fixture:雪", "other"), 7)]:
                with self.subTest(changed=auth != replacement, status=status):
                    path.write_text(client + auth)
                    path.chmod(0o600)
                    dest.write_text("untouched")
                    (base / "replacement").write_text(client + replacement)
                    result = subprocess.run(["zsh", "-fc", """
source scripts/common.sh
soraswap_curl_for_config "$FIXTURE/client" -sS -o "$FIXTURE/destination" https://torii.invalid/status
"""], cwd=ROOT, capture_output=True, text=True,
                        env={**os.environ, "SORASWAP_CURL_BIN": str(fake), "FIXTURE": folder,
                             "SHIM_STATUS": str(status), "SORASWAP_PUBLIC_ENV": ""})
                    self.assertEqual(path.read_text(), client + replacement)
                    if auth == replacement:
                        self.assertEqual(result.returncode, status, result.stderr)
                        self.assertEqual((result.stdout, result.stderr), ("response", "diagnostic"))
                        self.assertEqual(dest.read_text(), "staged")
                    else:
                        self.assertEqual(result.returncode, 1)
                        self.assertEqual(result.stdout, "")
                        self.assertNotIn("diagnostic", result.stderr)
                        self.assertNotIn("fixture:雪", result.stderr)
                        self.assertNotIn(expected, result.stderr)
                        self.assertIn("suppressed", result.stderr)
                        self.assertEqual(dest.read_text(), "untouched")

    def test_captured_outputs_against_lean(self):
        build_lean_modules("SoraSwap.SeedDispatch")
        # "ab" appears only after decoding the body on its own in the third case.
        bad = b"HTTP/2 200\r\nx-iroha-fanout-routes-failed: 1\r\n"
        clean = [b"\xff\0", b"note", b"", b"file-1", b"file-2"]
        cases = [
            (clean, 0, b"\n", 0), (clean, 7, b"\n", 0),
            ([b"", b"", b"\\", br"\u0061b"], 7, b"\n", 1),
            ([b"a", b"b", b""], 0, b"\n", 1),
            ([b"", b"", b"ab"], 0, b"\n", 1),
            ([b"x", b"", b"", b"y", b"YWI="], 0, b"\n", 1),
            ([b"x", b"", bad], 0, b"\n", 3),
            ([b"x", b"", bad], 7, b"\n", 0),
            ([b"b", b"", b"", b"a"], 7, b"\n", 1),
            ([b"b", b"", b"", b"a"], 0, b"\n", 1),
            (clean, 7, b"!", 1),
            ([b"", b"", b""], 0, b"\n", 0),
        ]
        commands, observed = [], []
        for files, status, auth, expected in cases:
            with self.subTest(files=files, status=status), tempfile.TemporaryDirectory() as tmp:
                roles = ["stdout", "stderr", "headers"] + ["response"] * (len(files) - 3)
                staged = [config.create_owned_file(raw, family="curl-" + role, directory=tmp)
                          for role, raw in zip(roles, files, strict=True)]
                targets = [Path(tmp) / f"out{i}" for i in range(len(files) - 3)]
                for target in targets:
                    target.write_bytes(b"original")
                args = config.argparse.Namespace(status=status, staged=staged, targets=targets)
                streams = {1: bytearray(), 2: bytearray()}
                write = os.write

                def short_write(fd, raw):
                    if fd in streams:
                        streams[fd].extend(raw[:1])
                        return 1
                    return write(fd, raw[:1])

                # Replace every staged payload immediately after all checks.
                check = config.complete_fanout

                def change_stages(headers):
                    for path in staged:
                        Path(path).write_bytes(b"ab")
                    return check(headers)

                with (patch.object(config.os, "fdopen", return_value=io.BytesIO(auth)),
                      patch.object(config.os, "write", side_effect=short_write),
                      patch.object(config, "complete_fanout", side_effect=change_stages)):
                    code = config.release_curl_output(args, {"account": {"private_key": "ab"}}, ROOT.stat())
                self.assertEqual(code, expected)
                if code:
                    self.assertFalse(any(streams.values()))
                    self.assertTrue(all(path.read_bytes() == b"original" for path in targets))
                    observed.append([])
                else:
                    result = [path.read_bytes() for path in targets] + list(streams.values())
                    self.assertEqual(result, files[3:] + files[:2])
                    observed.append(list(map(list, result)))
                fs = [f"(true,{list(raw)})" for raw in files]
                capture = "⟨" + ",".join(fs[:3]) + ",[" + ",".join(fs[3:]) + "]⟩"
                paths = json.dumps([str(path) for path in targets])
                commands.append(f"(SeedDispatch.dispatch {paths} c k (some {list(auth)}) {capture} "
                                f"{str(status == 0).lower()} {str(check(files[2])).lower()}).getD []")
        result = evaluate("""import SoraSwap.SeedDispatch
open SoraSwap
def c : ResponseTokens.Codecs := """ + lean_codec(["ab"]) + """
def k : ClientEcho.Credentials := ⟨some "ab", none, []⟩
#eval [""" + ", ".join(commands) + "]\n")
        self.assertEqual(result, observed)

    def test_capture_identity_limit_and_destinations(self):
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(config.create_owned_file(b"first", family="curl-stdout", directory=tmp))
            self.assertEqual(config.read_curl_file(str(path), "stdout", 5), b"first")
            for role, limit in [("stdout", 4), ("response", 100)]:
                with self.assertRaises(config.ConfigError):
                    config.read_curl_file(str(path), role, limit)
            with patch.object(config, "_read_complete", return_value=b"fi"):
                with self.assertRaises(config.ConfigError):
                    config.read_curl_file(str(path), "stdout", 5)
            other = Path(tmp) / "owned"
            other.write_bytes(b"replacement")
            other.chmod(0o600)
            other.replace(path)
            with self.assertRaises(config.ConfigError):
                config.read_curl_file(str(path), "stdout", 100)
            with self.assertRaises(config.ConfigError):
                config.write_curl_body(str(path), b"body", path.stat())
            other.symlink_to(path)
            with self.assertRaises(OSError):
                config.write_curl_body(str(other), b"body", ROOT.stat())
            other.unlink()
            os.link(path, other)
            with self.assertRaises(config.ConfigError):
                config.write_curl_body(str(other), b"body", ROOT.stat())
            self.assertEqual(path.read_bytes(), b"replacement")

    def test_failure_headers_are_checked_for_each_success(self):
        for reason in ("failed", "denied", "unavailable", "not-found"):
            for value in ("", "0", "00", "+0", "1", "x", "9" * 5000):
                header = f"X-Iroha-Fanout-Routes-{reason}: {value}\r\n".encode()
                self.assertTrue(config.complete_fanout(b"HTTP/2 400\r\n" + header))
                raw = b"HTTP/1.1 204 no content\r\n" + header + b"\r\nHTTP/2 200\r\n"
                self.assertEqual(config.complete_fanout(raw), value == "0")

    def test_single_pass_json_escapes_in_mixed_binary_output(self):
        cases = [
            (b"", b""),
            (bytes(range(256)), bytes(range(256))),
            (br'\"\/\\\b\f\n\r\t', b'"/\\\b\f\n\r\t'),
            (b"\xff\x00" + br'\u0000\u007F\u0080' + b"\xfe", b"\xff\x00\x00\x7f\xc2\x80\xfe"),
            (br'\u07ff\u0800\uD7ff\ue000\uFFFF', "\u07ff\u0800\ud7ff\ue000\uffff".encode()),
            (br'\uD800\udC00\uDbfF\uDfff', "\U00010000\U0010ffff".encode()),
            (br'\uD83d\udE00\uD834\uDD1E', "😀𝄞".encode()),
            (br'\ud800\u0041\uDc00', br'\ud800A\uDc00'),
            (br'\uDC00\uD800\uD801\udc01', br'\uDC00\uD800' + "\U00010401".encode()),
            (br'\uD800\udc0z\uDfff', br'\uD800\udc0z\uDfff'),
            (br'\U0041\q\u0x4a\u041' + b"\\", br'\U0041\q\u0x4a\u041' + b"\\"),
            (br'\u12"\u0041"', br'\u12"A"'),
            (br'prefix\"\u0041"', b'prefix"A"'),
            (br'\\u0041\u005cu0041', br'\u0041\u0041'),
            (br'\\\u0041', br'\A'),
        ]
        inputs = [list(raw) for raw, _ in cases]
        answers = evaluate("""
import SoraSwap.OutputEscapes
def inputs : List (List UInt8) := """ + str(inputs) + """
#eval inputs.map fun bs => (SoraSwap.OutputEscapes.decode bs).map UInt8.toNat
""")
        for (raw, expected), answer in zip(cases, answers, strict=True):
            with self.subTest(raw=raw):
                self.assertEqual(config._decode_output_escapes(raw), expected)
                self.assertEqual(bytes(answer), expected)

    def test_private_key_basic_and_file_bytes(self):
        key, password, token = 'testkey_42', 'synthetic#密碼', '😀file:token/%"κ'
        # Keep the start of the encoded password off a Base64 block boundary.
        login = "sample"
        joined = login + ":" + password
        encoded = variants(joined)[-1]
        seeds = [key, password, joined, encoded, "Basic " + encoded, token]
        data = {"account": {"private_key": key}, "basic_auth": {"web_login": login, "password": password}}
        quote_lean = lambda s: json.dumps(s, ensure_ascii=False)

        program = """
import SoraSwap.SeedScreen
open SoraSwap.ClientEcho
open SoraSwap.SeedScreen (passed)
def codec : SoraSwap.ResponseTokens.Codecs := """ + lean_codec(seeds) + """
def keys : Credentials := ⟨some """ + quote_lean(key) + ', some (' + quote_lean(login) + ', ' + quote_lean(password) + \
            "), [" + quote_lean(token) + """]⟩
def check (bs : List UInt8) := passed codec keys [(true, bs.take 7), (true, bs.drop 7)]
#eval [passed codec keys [(false, []), (true, [])],
       passed codec keys [(true, []), (false, []), (true, [])],
       passed codec keys [(true, []), (false, [])],
       passed codec keys [(true, []), (true, [])],
"""
        observations = [False, False, False, True]
        inputs = []
        for seed in seeds:
            for variant in variants(seed):
                payload = variant.encode()
                inputs.extend([payload, b"\xff\x00--" + payload + b"\xfe", payload[:-1]])
        inputs.extend([b"", b"public", bytes(range(24))])
        escaped_basic = f"\\u{ord(encoded[0]):04X}{encoded[1:]}".encode()
        # The staged reads split at 7, including within an escape, between
        # a backslash and an opening quote, and between a surrogate pair.
        hidden = [
            br'{"key":"t\u0065stkey_42"}',
            b"\xff\x00--" + br'"t\u0065stkey_42"' + b"\xfe",
            br'prefix\"\u0074estkey_42"',
            br'"\uD83d\udE00file:token\/%\"\u03bA"',
            br'\uD800t\u0065stkey_42\uDc00',
            br'sample:syntheti\u0063#\u5BC6\u78bC',
            quote(password, safe="").replace("%23", r"\u002523").encode(),
            json.dumps(variants(token)[1]).encode(),
            b"Authorization: Basic " + escaped_basic + b"\r\n",
            br"X-Auth: \u0042asic\u0020" + escaped_basic,
        ]
        clear = [
            br'{"key":"t\\u0065stkey_42"}',
            br't\u005cu0065stkey_42',
            br't\uD800estkey_42',
            br't\u006Zstkey_42',
            b"\xff\x80\x00" + br'"\uD83D\udE00public"',
        ]
        for body in hidden:
            self.assertFalse(any(v.encode() in body for s in seeds for v in variants(s)))
        inputs.extend(hidden + clear)
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / "synthetic"
            path.write_text(token + "\n")
            path.chmod(0o600)
            for body in inputs:
                try:
                    config.assert_output_has_no_credentials(body, data, secret_files=[str(path)])
                except config.ConfigError as exc:
                    self.assertEqual(str(exc), "command output contained credential material and was suppressed")
                    observations.append(False)
                else:
                    observations.append(True)
                if body in hidden or body in clear:
                    with self.subTest(body=body):
                        self.assertEqual(observations[-1], body in clear)
        program += ",\n".join("check " + str(list(x)) for x in inputs) + "]\n"
        self.assertEqual(evaluate(program), observations)

    def test_signing_seed_bytes_hex_and_base64_across_reads(self):
        seed = b"\xfb\xff\xff\x00" + bytes(range(0x90, 0xac))
        digits = seed.hex()
        mixed = "".join(ch.upper() if i % 2 == 0 else ch for i, ch in enumerate(digits)).encode()
        encoded = base64.b64encode(seed)
        private_der = bytes.fromhex("302e020100300506032b657004220420") + seed
        encoded_der = base64.b64encode(private_der)
        self.assertTrue(encoded.startswith(b"+///") and encoded.endswith(b"="))
        self.assertNotIn(encoded[:-1], encoded_der)
        key = "802620" + mixed.decode().swapcase()
        other = "802620" + bytes(range(32)).hex()
        # Hex can touch other hex digits. Binary can surround escaped bytes.
        leaks = {
            "binary": b"\xff" + seed + b"\xfe",
            "binary-escaped": seed[:3] + br"\u0000" + seed[4:],
            "hex-lower": b"0" + digits.encode() + b"1",
            "hex-upper": b":" + digits.upper().encode(),
            "hex-mixed": b":" + mixed + b".",
            "private-tag-mixed": b"802620" + mixed,
            "public-tag-mixed": b"eD0120" + mixed,
            "public-tag-quoted": br'"Ed0120\u0046' + mixed[1:] + b'"',
            "hex-quoted": br'prefix\"\u0046' + mixed[1:] + b'"',
            "base64": b":" + encoded + b".",
            "unpadded": b"[" + encoded[:-1] + b"]",
            "base64-quoted": b'"' + encoded.replace(b"/", br"\/") + b'"',
            "unpadded-quoted": br'"\u002b' + encoded[1:-1] + b'"',
            "der": private_der,
            "der-base64": b"DER[" + encoded_der + b"]",
            "der-quoted": br'"\u004d' + encoded_der[1:] + b'"',
        }
        clear = {
            "binary-short": seed[:-1],
            "binary-double-escaped": seed[:3] + br"\\u0000" + seed[4:],
            "hex-short": mixed[:-1],
            "different-public-bytes": b"ed0120" + b"15" * 32,
            "hex-gap": mixed[:10] + b" " + mixed[10:],
            "base64-short": encoded[:-2],
            "base64-case": encoded.swapcase(),
            "der-base64-short": encoded_der[:-1],
        }
        probes = leaks | clear
        # Only the account key is stripped. Staged tokens and Basic
        # passwords have their own exact selection rules.
        profiles = [
            ("private", key, None, None, True),
            ("marked-seed", "ed25519:" + key, None, None, True),
            ("marked-pair", "ed25519:802640" + digits + "24" * 32, None, None, True),
            ("padded-pair", "\u00a0802640" + digits + "00" * 32 + " ", None, None, True),
            ("staged-pair", other, "802640" + digits + "00" * 32, None, True),
            ("password-pair", None, None, "ed25519:802640" + digits + "BB" * 32, True),
            ("padded", "  " + key + " ", None, None, True),
            ("unicode-padding", "\u00a0\u2003" + key + "\u3000", None, None, True),
            ("staged", other, "802620" + digits.upper(), None, True),
            ("password", None, None, key, True),
            ("password-padding", None, None, " " + key + " ", False),
            ("not-space", "\u200b" + key, None, None, False),
            ("inner-space", " " + key[:9] + " " + key[9:] + " ", None, None, False),
            ("public-tag", "ed0120" + digits, None, None, False),
            ("wrong-tag", None, "802621" + digits, None, False),
            ("truncated", key[:-1], None, None, False),
            ("extended", key + "0", None, None, False),
            ("non-hex", key[:-1] + "g", None, None, False),
        ]
        credentials, tokens, observations = [], [], []
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / "token"
            for label, private, staged, password, protected in profiles:
                # A public field alone must never select a signing seed.
                data = {"account": {"public_key": "ed0120" + digits}}
                secret_files, files = [], []
                account = login = "none"
                if private:
                    tokens.append(private)
                    data["account"]["private_key"] = private
                    account = f"some {json.dumps(private, ensure_ascii=False)}"
                if staged:
                    path.write_text(staged + "\n")
                    path.chmod(0o600)
                    secret_files.append(str(path))
                    files.append(staged)
                    tokens.append(staged)
                if password:
                    joined = "login:" + password
                    basic = variants(joined)[-1]
                    tokens.extend([password, joined, basic, "Basic " + basic])
                    data["basic_auth"] = {"web_login": "login", "password": password}
                    login = f'some ("login", {json.dumps(password)})'
                credentials.append(f"⟨{account}, {login}, {json.dumps(files)}⟩")
                row = []
                for name, raw in probes.items():
                    with self.subTest(profile=label, probe=name):
                        try:
                            config.assert_output_has_no_credentials(raw, data, secret_files=secret_files)
                        except config.ConfigError as exc:
                            self.assertEqual(str(exc), "command output contained credential material and was suppressed")
                            passed = False
                        else:
                            passed = True
                        self.assertEqual(passed, not protected or name in clear)
                        row.append([passed] * 3)
                observations.append(row)
        program = """
import SoraSwap.SeedScreen
open SoraSwap.ClientEcho
open SoraSwap.SeedScreen (passed)
def codec : SoraSwap.ResponseTokens.Codecs := """ + lean_codec(tokens) + """
def profiles : List Credentials := [""" + ", ".join(credentials) + """]
def probes : List (List UInt8) := """ + str([list(b) for b in probes.values()]) + """
def replay (k : Credentials) (bs : List UInt8) :=
  [5, bs.length / 2, bs.length - 2].map fun n =>
    passed codec k [(true, bs.take n), (true, bs.drop n)]
#eval profiles.map fun k => probes.map (replay k)
"""
        self.assertEqual(evaluate(program), observations)

    def test_inline_key_spellings(self):
        seed = "EfA0" * 16
        public = "CD12" * 16
        token = "802620" + seed
        pair = "802640" + seed + public
        cases = []
        for marker in ("", "ed25519:"):
            for body in (token, pair):
                cases.append((marker + body, token))
                for wrong in (body[:-1], body + "0", body + "\n", "0x" + body,
                              body[:6] + "ｂ" + body[7:], body[:6] + " " + body[7:]):
                    cases.append((marker + wrong, None))
            cases.extend((marker + s, None) for s in (
                "802640" + seed, token + public, pair[:-1] + "G",
                "ed0120" + seed, "802640" + seed + seed + public, "ED25519:" + pair))
        cases.extend([("ed25519:ed25519:" + pair, None), ("", None),
                      ("802620" + "0" * 64, "802620" + "0" * 64)])
        for raw, expected in cases:
            self.assertEqual(config._ed25519_seed_token(raw), expected)
        # Compare the value selected by each parser, including its hex case.
        entries = ", ".join(
            "(" + json.dumps(raw, ensure_ascii=False) + ", " +
            ("none" if expected is None else "some " + json.dumps(expected)) + ")"
            for raw, expected in cases)
        program = """
import SoraSwap.ClientEcho
def cases : List (String × Option String) := [""" + entries + """]
#eval cases.map fun (s,t) => SoraSwap.InlineKey.normalize s == t
"""
        self.assertEqual(evaluate(program), [True] * len(cases))

    def test_inline_credential_encodings(self):
        digits = "1afB" * 16
        public = "34" * 32
        seed = "802620" + digits
        pair = "ed25519:802640" + digits + public
        configured = " " + pair + "\t"
        data = {"account": {"private_key": configured}}
        for secret in (configured, pair, seed):
            for encoded in variants(secret):
                with self.assertRaisesRegex(config.ConfigError, "credential material"):
                    config.assert_output_has_no_credentials(encoded.encode(), data, secret_files=[])
        # The public half must not be treated as a second seed.
        config.assert_output_has_no_credentials(public.encode(), data, secret_files=[])
        config.assert_output_has_no_credentials(bytes.fromhex(public), data, secret_files=[])

    def test_inline_projection_drift(self):
        source = ast.parse(proof.CLIENT.read_text())
        text = proof.MODEL.with_name("InlineKey.lean").read_text()
        proof.check_inline(source, text)
        for before, after in [
            ("take 8", "take 9"), ("drop 8", "drop 7"), ("ed25519:", "ed25519"),
            ("802640", "802620"), ("take 64", "take 32"), ("drop 70", "drop 6"),
            ("parse .secret pub", "parse .secret secret"), ("map Prod.fst", "map Prod.snd"),
        ]:
            self.assertIn(before, text)
            with self.assertRaises(ValueError):
                proof.check_inline(source, text.replace(before, after, 1))

    def test_selected_ed25519_record_across_cli_parts(self):
        digits = bytes(range(0xA0, 0xC0)).hex().upper().encode("ascii")
        token = b"802620" + digits
        self.assertEqual(len(token), 70)
        # Omit the tag so only seed detection can match. In the second
        # stream the escape for the middle B crosses the staging boundary.
        plain = (b'"' + digits[:32], digits[32:] + b'"')
        escaped = (plain[0] + br"\u00", b"42" + digits[33:] + b'"')
        self.assertEqual(json.loads(b"".join(escaped)), digits.decode("ascii"))

        with tempfile.TemporaryDirectory() as tmp:
            for ending in (b"", b"\n"):
                path = config.create_owned_file(token + ending, family="fixture", directory=tmp)
                self.assertEqual(config.read_secret_token_file(path), token.decode("ascii"))
                for parts in (plain, escaped):
                    with self.subTest(ending=ending, escaped=parts == escaped):
                        self.assertEqual(scan_cli(tmp, parts), 0)
                        for part in parts:
                            self.assertEqual(scan_cli(tmp, [part], path), 0)
                        with self.assertRaisesRegex(config.ConfigError, "^command output contained "
                                                    "credential material and was suppressed$"):
                            scan_cli(tmp, parts, path)

            # Python's generic token reader also accepts CRLF. The native
            # Ed25519 file parser allows only a single optional LF.
            path = config.create_owned_file(token + b"\r\n", family="fixture", directory=tmp)
            self.assertEqual(config.read_secret_token_file(path), token.decode("ascii"))

    def test_cli_inline_and_file_signers(self):
        first = bytes(range(0x80, 0xA0))
        second = bytes(range(0xC0, 0xE0))
        inline = {"private_key": "802620" + first.hex().upper()}
        token = ("802620" + second.hex().upper() + "\n").encode("ascii")
        # Probe each bare payload separately so one rejection cannot mask
        # a missing check for the other signer.
        probes = {"inline": first.hex(), "file": second.hex(),
                  "public": "ed0120" + bytes(range(32)).hex().upper()}
        with tempfile.TemporaryDirectory() as tmp:
            path = config.create_owned_file(token, family="fixture", directory=tmp)
            for selected, account, files, protected in [
                ("both", inline, [path], {"inline", "file"}),
                ("inline only", inline, [], {"inline"}),
                ("file only", {}, [path], {"file"}),
            ]:
                for source, text in probes.items():
                    with self.subTest(selected=selected, source=source):
                        output = json.dumps({"result": text}).encode("ascii")
                        if source in protected:
                            with self.assertRaisesRegex(config.ConfigError, "^command output contained "
                                                        "credential material and was suppressed$"):
                                scan_cli(tmp, [output], *files, account=account)
                        else:
                            self.assertEqual(scan_cli(tmp, [output], *files, account=account), 0)

    def test_whitespace_preserves_literal_and_signer_credential_encodings(self):
        key = "802620" + "1aB2" * 16
        # Full login/password or opaque private strings retain exact
        # matching. Only a complete stripped signing key adds extra forms.
        configured = "\u00a0\t " + key + " \u2007"
        opaque = "  not-a-multihash  "
        tokens = [configured, key, opaque]
        probes = [base64.b64encode(value.encode()) for value in tokens + [opaque.strip()]]
        probes += [base64.b64encode(key.encode()).replace(b"g", br"\u0067", 1),
                   base64.b64encode(key.encode())[:-1], b"ordinary diagnostic"]
        self.assertNotEqual(probes[1], probes[4])
        observations = []
        for value in (configured, opaque):
            row = []
            for raw in probes:
                with self.subTest(profile=value == configured, probe=raw):
                    try:
                        config.assert_output_has_no_credentials(
                            raw, {"account": {"private_key": value}}, secret_files=[])
                    except config.ConfigError as error:
                        self.assertEqual(str(error), "command output contained credential material and was suppressed")
                        row.append(False)
                    else:
                        row.append(True)
            observations.append(row)
        self.assertEqual(observations, [[False, False, True, True, False, True, True],
                                        [True, True, False, True, True, True, True]])
        program = """
import SoraSwap.SeedScreen
open SoraSwap.ClientEcho
open SoraSwap.SeedScreen (passed)
def codec : SoraSwap.ResponseTokens.Codecs := """ + lean_codec(tokens) + """
def keys : List String := """ + json.dumps([configured, opaque], ensure_ascii=False) + """
def probes : List (List UInt8) := """ + str([list(b) for b in probes]) + """
#eval keys.map fun s => probes.map fun bs => passed codec ⟨some s, none, []⟩ [(true,bs)]
"""
        self.assertEqual(evaluate(program), observations)

    def test_escape_decoder_drift(self):
        source = proof.MODEL.with_name("OutputEscapes.lean").read_text()
        proof.check_decoder(source)
        for old, new in [
            ("| 47 => some 47", "| 47 => some 92"),
            ("(hi - 55296) * 1024", "(hi - 55296) * 512"),
            ("run bs.length bs", "run (bs.length / 2) bs"),
        ]:
            with self.subTest(old=old):
                self.assertIn(old, source)
                with self.assertRaises(ValueError):
                    proof.check_decoder(source.replace(old, new))

    def test_credential_policy_drift(self):
        inputs = [p.read_text() for p in (proof.CLIENT, proof.SHELL, proof.MODEL, proof.SHARED)]
        proof.check(*inputs)
        for i, old, new in [
            (0, 'tokens.add(private_key)', 'tokens.add("public")'),
            (0, 'signing_key = private_key.strip()', 'signing_key = private_key'),
            (0, 'tokens.add(signing_key)', 'pass'),
            (0, '_ed25519_seed_token(signing_key) is not None', 'signing_key'),
            (0, 'text.removeprefix("ed25519:")', 'text'),
            (0, '802640[0-9A-Fa-f]{128}', '802640[0-9A-Fa-f]{64}'),
            (0, 'body[6:70]', 'body[70:]'),
            (0, 'seeds = {_ed25519_seed_token(token) for token in tokens}', 'seeds = set()'),
            (0, 'tokens.update(seed for seed in seeds if seed is not None)', 'pass'),
            (0, 'tokens.update({password, joined', 'tokens.update({joined'),
            (0, 'tokens.add(read_secret_token_file(path))', 'pass'),
            (0, 'expanded.add(urllib.parse.quote(token, safe=""))', 'pass'),
            (0, 'expanded = set(tokens)', 'expanded = set()'),
            (0, 'token.encode("utf-8") in raw', 'token.encode("utf-8") == raw'),
            (0, 'decoded = _decode_output_escapes(raw)', 'decoded = raw'),
            (0, 'token.encode("utf-8") in decoded', 'token.encode("utf-8") == decoded'),
            (0, 'if _contains_signing_seed(token, raw, decoded):', 'if False:'),
            (0, 'if _contains_signing_seed(token, raw, decoded):', 'if _contains_signing_seed(token, raw, raw):'),
            (0, 're.fullmatch(r"802620', 're.match(r"802620'),
            (0, '802620[0-9A-Fa-f]{64}', 'ed0120[0-9A-Fa-f]{64}'),
            (0, 'bytes.fromhex(token[6:])', 'bytes.fromhex(token[8:])'),
            (0, '302e020100300506032b657004220420', '302e020100300506032b657004220421'),
            (0, 'base64.b64encode(seed)[:-1]', 'base64.b64encode(seed)'),
            (0, 'for stream in (raw, decoded)', 'for stream in (raw,)'),
            (0, 'if seed in stream or', 'if'),
            (0, 'or encoded_seed in stream', ''),
            (0, 'or encoded_der in stream', ''),
            (0, 'digits in stream.lower()', 'digits in stream'),
            (0, '_OUTPUT_ESCAPE.finditer(raw)', '_OUTPUT_ESCAPE.finditer(raw[1:])'),
            (0, 'if protect_prefixes:\n        _check_output_fragments', 'if False:\n        _check_output_fragments'),
            (0, 'secret_files=args.secret_file, protect_prefixes=True', 'secret_files=args.secret_file'),
            (0, 'compact[:44]', 'compact[:43]'),
            (0, 'following = low', 'following = after'),
            (0, 'next_pending.add(left)', 'pass'),
            (0, 'raw[start:end + 6]', 'raw[start:end + 5]'),
            (0, 'def _decode_output_escapes(', '_OUTPUT_ESCAPE = None\ndef _decode_output_escapes('),
            (0, '[89aAbB]', '[89]'),
            (0, '[c-fC-F]', '[c-f]'),
            (0, '[0-9a-fA-F]{4}', '[0-9a-f]{4}'),
            (0, 'b"/": b"/"', 'b"/": b""'),
            (0, '0xD800) << 10', '0xD800) << 9'),
            (0, 'decoded.extend(escape)', 'pass'),
            (0, 'view[cursor:match.start()]', 'view[:match.start()]'),
            (0, 'decoded.extend(view[cursor:])', 'pass'),
            (0, 'word[i] == 92', 'False'),
            (0, 'len(word) - 11', 'len(word) - 10'),
            (0, 'bytes.fromhex(seed[6:])', 'bytes.fromhex(seed[8:])'),
            (0, 'len(right) < len(escape)', 'len(right) <= len(escape)'),
            (0, 'decoded.endswith(left)', 'False'),
            (0, 'escape.startswith(right)', 'True'),
            (0, 'for payload in outputs:', 'for payload in outputs[:1]:'),
            (0, 'b"".join(files[:2])', 'b"".join(files[:1])'),
            (0, 'payload, data, secret_files=[], protect_prefixes=True',
                'payload, data, secret_files=[], protect_prefixes=False'),
            (0, '_decode_output_escapes(raw, cuts=cuts)', '_decode_output_escapes(raw)'),
            (0, 'MAX_DIAGNOSTIC_BYTES + 1', 'MAX_DIAGNOSTIC_BYTES'),
            (0, 'check_sent_auth(data)', 'pass'),
            (0, 'remaining -= len(raw)', 'pass'),
            (0, 'for raw in files:', 'for raw in files[:1]:'),
            (0, 'and not complete_fanout(files[2])', 'and False'),
            (0, 'write_curl_bytes(1, files[0])', 'write_curl_bytes(1, files[2])'),
            (0, 'write_curl_body(target, body, config)', 'write_curl_body(target, Path(target).read_bytes(), config)'),
            (0, 'or opened.st_size > remaining', 'or False'),
            (0, 'if identity(os.fstat(fd)) != identity(opened):', 'if False:'),
            (0, 'captured.read(len(expected) + 1)', 'captured.read(len(expected))'),
            (0, 'hmac.compare_digest(sent, expected)', 'True'),
            (0, 'if ":" in login:', 'if False:'),
            (0, 'MAX_DIAGNOSTIC_BYTES = 10_485_760', 'MAX_DIAGNOSTIC_BYTES = 20'),
            (0, 'return lines[0]', 'return ""'),
            (1, '--staged "$stdout_file"', '--staged "$stderr_file"'),
            (1, 'release-curl-output', 'assert-output-clean'),
            (1, 'secret_args+=(--secret-file "$secret_file")', 'secret_args=()'),
            (1, '3< <(builtin printf', '4< <(builtin printf'),
            (1, 'readonly auth_line', 'auth_line=""'),
            (1, 'noxtrace noallexport', 'noallexport'),
            (1, 'curl_args+=(-- "$request_url")', 'curl_args+=("$request_url")'),
            (1, '-q --globoff --compressed', '-q --compressed'),
            (1, 'origin = f"{parsed.scheme.lower()}://{host_literal}"', 'origin = "https://other.invalid"'),
            (1, 'local +x inspected auth_line', 'local inspected auth_line'),
            (1, '# Validation and delivery', 'command cat "$stdout_file"\n      # Validation and delivery'),
            (2, ' ++ k.files', ' ++ []'),
            (2, 'DecodedReply.trim AccessLog.Projection.space s', 's'),
            (2, 'k.privateKey.toList.map signerKey', 'k.files.map signerKey'),
            (2, 'InlineKey.normalize s', 'none'),
            (2, 'tokens ++ tokens.filterMap InlineKey.normalize', 'tokens'),
            (2, 'reader.1 && clean', 'true && clean'),
            (2, 'raw.take (maximum + 1)', 'raw.take maximum'),
            (2, 'List.IsInfix (utf8 s) read', 'utf8 s = read'),
            (2, 'OutputEscapes.decode raw', 'raw'),
            (2, 'List.IsInfix (utf8 s) decoded', 'utf8 s = decoded'),
            (2, '&& unescaped c k reader.2', '&& true'),
            (2, '&& SeedEcho.Projection.clean (selected c k) reader.2', '&& true'),
            (3, '[password, joined, encoded,', '[joined, encoded,'),
            (3, 'c.urlQuote s, c.base64 s', 'c.urlQuote s, s'),
        ]:
            with self.subTest(index=i, old=old):
                mutated = inputs.copy()
                self.assertIn(old, mutated[i])
                mutated[i] = mutated[i].replace(old, new)
                with self.assertRaises(ValueError):
                    proof.check(*mutated)
