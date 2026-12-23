# SPDX-License-Identifier: Apache-2.0
"""Synthetic client metadata and authority tests. No live configs or CLI."""
import base64
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
import check_public_key_role as proof
import secure_client_config as client
import serve_contract_console as console
from lean_test_support import build_lean_modules
from test_client_echo import lean_codec

SEED = "0123ABcd" * 8
PRIVATE = "802620" + SEED
PUBLIC = "eD0120" + "abcdef01" * 8
PAIR = "802640" + SEED + PUBLIC[6:]
PREFIX = "ed25519:"
OTHER = "802620" + "bC" * 32
RETAGGED = "ed0120" + SEED.swapcase()
SEED64 = base64.b64encode(bytes.fromhex(SEED)).decode("ascii")
DER64 = base64.b64encode(bytes.fromhex("302e020100300506032b657004220420" + SEED)).decode("ascii")
RAW = "😀" * 8
RAW_PRIVATE = "802620" + RAW.encode().hex()
NETWORK = "hash:76E40E89A1C15BC92F38A01AD445D520004E8340E94A23A6A29E8AA233F5FABF#175F"


def lean_string(value):
    if any(ord(c) < 32 or ord(c) == 127 for c in value):
        return "(String.ofList [" + ",".join(f"Char.ofNat {ord(c)}" for c in value) + "])"
    return json.dumps(value, ensure_ascii=False)


class PublicKeyRole(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name).resolve()
        self.config = self.root / "client.toml"
        self.copied = self.root / "secure_client_config.py"
        shutil.copyfile(proof.CLIENT, self.copied)
        self.env = dict(PATH=os.environ["PATH"], HOME=str(self.root), TMPDIR=str(self.root),
                        SORASWAP_ROOT=str(self.root), SORASWAP_IROHA_ROOT=str(self.root),
                        SORASWAP_SECURE_CLIENT_CONFIG_TOOL=str(self.copied))

    def test_selector_matches_lean(self):
        # One escape layer may occur in a decoded TOML value, a path,
        # or a serialized metadata line. Inputs remain synthetic.
        def escaped(text):
            return text[:3] + f"\\u{ord(text[3]):04X}" + text[4:]

        self.assertTrue(SEED64.endswith("="))
        self.assertNotIn(SEED64[:-1], DER64)
        self.assertEqual(len(RAW.encode()), 32)
        self.assertEqual(len(PAIR), 134)
        raw_der = bytes.fromhex("302e020100300506032b657004220420").decode("ascii") + RAW
        cases = [
            (None, PRIVATE, True), (PUBLIC, PRIVATE, True), ("", None, True),
            ("ed0120fixture", "802620fixture", True), ("<public>", "<private>", True),
            ("operator", "fixture", True), ("unknown-format", None, True),
            ("ed0120" + "802620" + "f" * 58, PRIVATE, True),
            ("802620" + "1" * 63, PRIVATE, True), ("802620" + "０" * 64, PRIVATE, True),
            # An unconfigured field is scanned for whole seed and pair tags.
            (PAIR, None, False), (PREFIX + PAIR, None, False), ("π" + PAIR + "0", None, False),
            (PAIR[:-1], None, True), (PAIR[:-1] + "g", None, True),
            (PAIR[:70] + "０" * 64, None, True), ("802641" + PAIR[6:], None, True),
            # Configured keys use full matches after trimming. The second
            # half of a pair remains a legitimate public key.
            (PUBLIC, PAIR, True), (PUBLIC, PREFIX + PAIR, True),
            (SEED64, PAIR[:-1], True), (SEED64, PAIR + "0", True),
            (SEED64, PAIR[:-1] + "g", True), (SEED64, "ED25519:" + PAIR, True),
            (SEED64, PREFIX + PREFIX + PRIVATE, True),
            (RETAGGED, PREFIX + PRIVATE, False), (escaped(SEED64), PREFIX + PRIVATE, False),
            (SEED.swapcase(), PAIR, False), (SEED64[:-1], " \t" + PREFIX + PAIR + " ", False),
            (escaped(SEED.swapcase()), PREFIX + PAIR, False), (escaped(DER64), PAIR, False),
            (RAW, PREFIX + "802640" + RAW_PRIVATE[6:] + PUBLIC[6:], False),
            (r"\u0000" * 32, "802640" + "00" * 64, False),
            ("ordinary\nfield", PREFIX + PAIR, False),
            (PUBLIC, None, True), (PUBLIC, 1, True), (SEED, OTHER, True),
            (PRIVATE, None, False), ("prefix" + OTHER + "tail", PRIVATE, False),
            ("π" + PRIVATE + "0", None, False), (RETAGGED, PRIVATE, False),
            (SEED.lower(), "  " + PRIVATE + " ", False),
            ("x" + SEED.swapcase() + "z", PRIVATE, False),
            ("same", "  same", False), (" same  ", "same", False),
            ("x\ny", PRIVATE, False), ("a\x00b", PRIVATE, False),
            ("x\x7f", PRIVATE, False), (True, PRIVATE, False),
            ([PRIVATE], PRIVATE, False), ({"k": PRIVATE}, PRIVATE, False),
            ("κ:" + SEED64 + "-end", PRIVATE, False),
            (SEED64[:-1], " " + PRIVATE + " ", False),
            ('key="' + escaped(SEED64) + '"', PRIVATE, False),
            (escaped(SEED64[:-1]), PRIVATE, False),
            (escaped(SEED.swapcase()), PRIVATE, False),
            ("DER:" + DER64 + "@", PRIVATE, False), (escaped(DER64), PRIVATE, False),
            (raw_der, RAW_PRIVATE, False), (json.dumps(raw_der), RAW_PRIVATE, False),
            (json.dumps(raw_der[:-1] + "x"), RAW_PRIVATE, True),
            ("x" + RAW + "y", RAW_PRIVATE, False),
            (r"\uD83d\uDe00" + RAW[1:], RAW_PRIVATE, False),
            (r"\u0000" * 32, "802620" + "00" * 32, False),
            (r"\/" * 32, "802620" + "2f" * 32, False),
            (SEED64, OTHER, True), (SEED64[:-2], PRIVATE, True),
            (SEED64[:8] + "!" + SEED64[9:], PRIVATE, True),
            (DER64[:-1], PRIVATE, True), (RAW[:-1], RAW_PRIVATE, True),
            (SEED64, "ed0120" + SEED, True), (SEED64, "unknown", True),
            (SEED64, None, True), (escaped(SEED64).replace("\\", "\\\\"), PRIVATE, False),
        ]
        terms = []
        tokens = set()
        for candidate, private, expected in cases:
            with self.subTest(candidate=candidate):
                self.assertIs(client.public_key_role_ok(candidate, private), expected)
            key = private.strip() if isinstance(private, str) else ""
            stripped = candidate.strip() if isinstance(candidate, str) else ""
            token = client._ed25519_seed_token(key)
            if token is not None:
                tokens.add(token)
            strip = f"(fun _ => {lean_string(stripped)})"
            if isinstance(candidate, str):
                terms.append(f"FragmentFields.metadata codecs {strip} {lean_string(key)} {lean_string(candidate)}")
            else:
                field = ".absent" if candidate is None else ".other"
                terms.append(f"SeedFields.allowed {strip} {lean_string(key)} {field}")
        build_lean_modules("SoraSwap.FragmentFields")
        program = ("import SoraSwap.FragmentFields\nopen SoraSwap\n"
                   "def codecs : ResponseTokens.Codecs := " + lean_codec(sorted(tokens)) + "\n"
                   "#eval [" + ",\n".join(terms) + "]\n")
        result = subprocess.run(["lake", "env", "lean", "--stdin"], cwd=ROOT / "formal",
                                input=program, text=True, capture_output=True)
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        self.assertEqual(json.loads(result.stdout), [expected for _, _, expected in cases])

    def test_unencodable_public_field_is_denied(self):
        # A lone surrogate cannot be represented by a Lean string.
        self.assertFalse(client.public_key_role_ok("malformed\ud800", PRIVATE))
        self.assertFalse(client.public_key_role_ok("malformed\ud800", PREFIX + PAIR))

    def write(self, public, private=PRIVATE, path=None):
        path = path or self.config
        path.write_text(
            'chain = "00000000-0000-0000-0000-000000000000"\n'
            f'network_id = "{NETWORK}"\ntorii_url = "http://127.0.0.1:49180/"\n'
            '[account]\nchain_discriminant = 753\n'
            f'public_key = {json.dumps(public)}\nprivate_key = {json.dumps(private)}\n'
        )
        path.chmod(0o600)

    def cli(self, command, *args, stdin=""):
        return subprocess.run([sys.executable, "-I", str(self.copied),
                               "--repo-root", str(self.root), "--taira-chain-id", "unused",
                               "--taira-network-id", "unused", "--taira-discriminant", "369",
                               command, "--config", str(self.config), *args], cwd=self.root,
                              input=stdin, env=self.env, capture_output=True, text=True)

    def test_guard_complete_rendered_metadata_and_curl_origin(self):
        for misplaced in (OTHER, SEED.swapcase(), SEED.lower()):
            self.write(PUBLIC)
            self.config.write_text(self.config.read_text().replace(
                "00000000-0000-0000-0000-000000000000", "chain-" + misplaced))
            attempt = self.cli("inspect")
            self.assertEqual((attempt.returncode, attempt.stdout, attempt.stderr),
                             (1, "", "invalid public client metadata\n"))
            self.write(PUBLIC)
            self.config.write_text(self.config.read_text().replace("127.0.0.1", misplaced + ".example"))
            attempt = self.cli("inspect", "--format", "curl")
            self.assertEqual((attempt.returncode, attempt.stdout, attempt.stderr),
                             (1, "", "invalid public client origin\n"))
        # A canonical lowercase Base64 payload survives host normalization.
        hostname = "a" * 42 + "o"
        private = "802620" + base64.b64decode(hostname + "=").hex()
        self.write(PUBLIC, private)
        self.config.write_text(self.config.read_text().replace("127.0.0.1", hostname + ".example"))
        attempt = self.cli("inspect", "--format", "curl")
        self.assertEqual((attempt.returncode, attempt.stdout, attempt.stderr),
                         (1, "", "invalid public client origin\n"))
        for misplaced, private in [(SEED64, PRIVATE), (DER64, PRIVATE), (RAW, RAW_PRIVATE),
                                    (PAIR, OTHER), (SEED64, PREFIX + PAIR), (DER64, PREFIX + PRIVATE)]:
            self.write(PUBLIC, private)
            self.config.write_text(self.config.read_text().replace(
                "00000000-0000-0000-0000-000000000000", "chain-" + misplaced))
            attempt = self.cli("inspect")
            self.assertEqual((attempt.returncode, attempt.stdout, attempt.stderr),
                             (1, "", "invalid public client metadata\n"))
        self.write(PUBLIC)
        self.assertEqual(self.cli("inspect", "--format", "curl").stdout, "http://127.0.0.1:49180\n-\n")

    def test_signer_rejects_public_endpoint_or_network_carrying_key(self):
        for private, url in [(PRIVATE, "https://example.org/" + SEED.upper()),
                             (PREFIX + PAIR, "https://example.org/" + SEED.swapcase()),
                             (PRIVATE, "https://example.org/" + OTHER),
                             (PRIVATE, "https://example.org/" + SEED64[:-1]),
                             (PRIVATE, "https://example.org/" + DER64),
                             (RAW_PRIVATE, "https://example.org/" + RAW),
                             ("802620" + NETWORK[5:69].lower(), "https://example.org")]:
            cfg = {"network_id": NETWORK, "torii_url": url,
                   "account": {"private_key": private, "public_key": PUBLIC}}
            with patch.object(console, "read_signer_config_secure", return_value=cfg), \
                    patch.object(console, "derive_authority_from_public_key") as derive:
                with self.assertRaisesRegex(ValueError, "^invalid public signer endpoint or network$"):
                    console.load_signer_binding("local", str(self.config), None,
                                                source="explicit", repo_root=self.root)
                derive.assert_not_called()

    def test_standalone_metadata_and_treasury(self):
        treasury = self.root / "treasury.client.toml"
        for path, command in ((self.config, "inspect"), (treasury, "local-treasury")):
            self.write("operator")
            for public, private in [(OTHER, PRIVATE), (RETAGGED, PRIVATE), ([PRIVATE], PRIVATE),
                                    (PAIR, OTHER), (SEED64, PREFIX + PAIR), (DER64, PREFIX + PRIVATE),
                                    (SEED64, PRIVATE), (DER64, PRIVATE), (r"\u0000" * 32, "802620" + "00" * 32),
                                    ("opaque-secret", " opaque-secret "), (SEED, PRIVATE)]:
                with self.subTest(command=command, public=public):
                    self.write(public, private, path)
                    result = self.cli(command)
                    self.assertEqual(result.returncode, 1)
                    self.assertEqual(result.stdout, "")
                    self.assertEqual(result.stderr.strip(), "invalid client config account.public_key")
            self.write(PUBLIC, path=path)
            result = self.cli(command)
            self.assertEqual(result.returncode, 0, result.stderr)
            self.assertNotIn(SEED, result.stdout + result.stderr)
            observed = json.loads(result.stdout)["account_public_key"] if command == "inspect" else result.stdout.strip()
            self.assertEqual(observed, PUBLIC)

    def test_render_checks_effective_pair(self):
        self.write(PUBLIC)
        for overrides in [{"public_key": RETAGGED}, {"private_key": PUBLIC}, {"public_key": DER64},
                          {"public_key": OTHER[6:].swapcase(), "private_key": PREFIX + "802640" + OTHER[6:] + SEED},
                          {"public_key": RAW, "private_key": RAW_PRIVATE},
                          {"public_key": "opaque", "private_key": "opaque"}]:
            with self.subTest(overrides=overrides):
                result = self.cli("materialize", stdin=json.dumps(overrides))
                self.assertEqual((result.returncode, result.stdout), (1, ""))
                self.assertEqual(result.stderr.strip(), "invalid rendered account.public_key")

    def test_replacement_cannot_publish_original_signing_seed(self):
        treasury = self.root / "treasury.client.toml"
        for public, private in [(SEED.swapcase(), PRIVATE), (SEED64.rstrip("="), PRIVATE), (DER64, PRIVATE),
                                (SEED64, PREFIX + PAIR), (DER64, PREFIX + PRIVATE)]:
            with self.subTest(public=public, private=private):
                self.write(PUBLIC, " " + private + " ")
                fields = json.dumps({"public_key": public, "private_key": OTHER})
                for args in (("materialize",), ("local-treasury", "--create")):
                    result = self.cli(*args, stdin=fields)
                    self.assertEqual((result.returncode, result.stdout), (1, ""))
                    self.assertEqual(result.stderr.strip(), "invalid rendered account.public_key")
                    self.assertFalse(treasury.exists())
                self.write(public, OTHER, treasury)
                result = self.cli("local-treasury")
                self.assertEqual((result.returncode, result.stdout), (1, ""))
                self.assertEqual(result.stderr.strip(), "invalid local treasury public key")
                treasury.unlink()
        self.write("independent", OTHER, treasury)
        result = self.cli("local-treasury")
        self.assertEqual((result.returncode, result.stdout), (0, "independent\n"))

    def test_configured_converter_and_direct_guard(self):
        config = {"network_id": NETWORK, "account": {"chain_discriminant": 753}}
        with patch.object(console, "read_signer_config_secure", return_value=config), \
                patch.object(console, "derive_authority_from_public_key", return_value=("derived", None)) as derive:
            for candidate, private in [(OTHER, PRIVATE), (RETAGGED, PRIVATE), (" secret ", "secret"),
                                       (SEED64, PRIVATE), (DER64, PRIVATE), (RAW, RAW_PRIVATE),
                                       ("pre" + SEED.lower(), PRIVATE)]:
                config["account"].update(public_key=candidate, private_key=private)
                with self.assertRaisesRegex(ValueError, "^invalid signer account.public_key$"):
                    console.load_signer_binding("local", str(self.config), "derived",
                                                source="explicit", repo_root=self.root)
                derive.assert_not_called()
            config["account"].update(public_key=" " + PUBLIC, private_key=PRIVATE)
            selected = console.load_signer_binding("local", str(self.config), None,
                                                   source="explicit", repo_root=self.root)
            derive.assert_called_once_with(PUBLIC, "local", 753)
            self.assertEqual(selected.authority, "derived")
        with patch.object(console.subprocess, "run") as child:
            for candidate in (OTHER, PREFIX + PAIR, "prefix" + PAIR + "suffix"):
                self.assertEqual(console.derive_authority_from_public_key(candidate, "local"),
                                 (None, "invalid authority public key"))
            child.assert_not_called()

    def test_local_shell_uses_same_gate_with_no_fallback(self):
        # Source the real common functions in a clean environment. The only
        # address converter here records the synthetic public argument.
        script = """
source "$1"
iroha_cli() {
  print -rl -- "$@" > "$HOME/argv"
  print -r -- "synthetic-authority"
}
authority_from_config "$2"
"""
        def convert():
            return subprocess.run(["zsh", "-f", "-c", script, "fixture", str(proof.COMMON),
                                   str(self.config)], cwd=self.root, env=self.env,
                                  capture_output=True, text=True)

        record = self.root / "argv"
        for candidate in (OTHER, RETAGGED, SEED.upper(), SEED64[:-1], DER64):
            self.write(candidate)
            result = convert()
            self.assertNotEqual(result.returncode, 0)
            self.assertEqual(result.stdout, "")
            self.assertIn("invalid client config account.public_key", result.stderr)
            self.assertNotIn(candidate, result.stderr)
            self.assertFalse(record.exists())
        for candidate in (PUBLIC, "operator"):
            self.write(candidate)
            result = convert()
            self.assertEqual(result.returncode, 0, result.stderr)
            self.assertEqual(result.stdout.strip(), "synthetic-authority")
            self.assertEqual(record.read_text().splitlines()[-3:], ["--network-prefix", "753", candidate])
            self.assertNotIn(SEED, record.read_text())
            record.unlink()

    def test_metadata_check_observes_diagnostic_limit(self):
        with patch.object(client, "MAX_DIAGNOSTIC_BYTES", 6):
            self.assertTrue(client.public_key_role_ok("public", PRIVATE))
            self.assertFalse(client.public_key_role_ok("public!", PRIVATE))

    def test_public_field_fresh_start_inside_escape(self):
        private = "802620" + (b"u0041" + b"A" * 27).hex()
        text = r"\u0041\u0041" + "A" * 26
        self.assertTrue(client.public_key_role_ok(text[:-1], private))
        self.assertFalse(client.public_key_role_ok(text, private))
        self.assertFalse(client.public_key_role_ok(json.dumps({"key": text}), private))

    def test_drift(self):
        sources = [p.read_text() for p in (proof.CLIENT, proof.CONSOLE, proof.COMMON, proof.MODEL)]
        proof.check(*sources)
        for index, old, new in [
            (0, "import re\n", "import other as re\n"),
            (0, 're.search(r"802620', 're.fullmatch(r"802620'),
            (0, '|802640[0-9A-Fa-f]{128}', ''),
            (0, 'token = _ed25519_seed_token(secret)', 'token = secret'),
            (0, 'return "802620" + body[6:70]', 'return "802620" + body[70:]'),
            (0, 'def local_treasury(', '_ed25519_seed_token = None\n\ndef local_treasury('),
            (0, "public_key.strip() == secret", "False"),
            (0, 'str.maketrans("ABCDEF"', 'str.maketrans("ABCDEZ"'),
            (0, "token[6:].translate(fold)", "token[7:].translate(fold)"),
            (0, 'raw = public_key.encode("utf-8")', 'raw = public_key.encode("latin-1")'),
            (0, '{"private_key": token}', '{"private_key": None}'),
            (0, "protect_prefixes=True", "protect_prefixes=False"),
            (0, "if decoded != raw:", "if False:"),
            (0, "for stream in (raw, decoded)", "for stream in (decoded,)"),
            (0, "base64.b64encode(seed)[:-1]", "base64.b64encode(seed)"),
            (0, "or encoded_der in stream", ""),
            (0, 'digits in stream.lower()', 'digits in stream'),
            (0, 'if seed in stream or', 'if'),
            (0, 'import base64\n', 'import json as base64\n'),
            (0, 'def local_treasury(', '_contains_signing_seed = None\n\ndef local_treasury('),
            (0, '_OUTPUT_ESCAPE.finditer(raw)', '_OUTPUT_ESCAPE.finditer(raw[1:])'),
            (0, 'account.get("public_key"), account.get("private_key")', 'account.get("public_key"), None'),
            (0, '"account_public_key": account.get("public_key")', '"account_public_key": account.get("private_key")'),
            (0, "if not public_key_role_ok(public_key, private_key) or", "if False or"),
            (0, 'public_key, account.get("private_key")):', 'public_key, None):'),
            (0, 'public_key_role_ok(selected["account_public_key"],', 'public_key_role_ok(None,'),
            (0, 'ConfigError("invalid local treasury public key")', 'ConfigError(str(data))'),
            (0, "public_key_role_ok(rendered_metadata,", "public_key_role_ok('OK',"),
            (0, 'public_key_role_ok(metadata["torii_origin"],', 'public_key_role_ok(None,'),
            (0, 'ConfigError("invalid public client metadata")', 'ConfigError(rendered_metadata)'),
            (0, 'ConfigError("invalid client config account.public_key")', 'ConfigError(str(account))'),
            (0, 'if production:\n        if parsed.scheme', 'if production:\n        print(account)\n        if parsed.scheme'),
            (1, "    public_key_role_ok,", ""),
            (1, "public_key_role_ok(public_key, private_key)", "public_key_role_ok(public_key, None)"),
            (1, "not public_key_role_ok(public_key, None)", "False"),
            (1, "public_key_role_ok(network_id, private_key)", "True"),
            (1, "public_key_role_ok(torii_url, private_key)", "True"),
            (1, '"invalid signer account.public_key"', "private_key"),
            (1, "str(value).strip() if isinstance(value, str) and value.strip()", "str(value) if value"),
            (2, '''jq -r '.account_public_key // empty' ''', '''jq -r '.account_profile // empty' '''),
            (2, 'account_public_key_from_config "$config"', 'account_toml_string_value "$config" public_key'),
            (2, 'account_for_public_key "$grant_config" "$public_key"',
             'account_for_public_key "$grant_config" "$other"'),
            (3, "window 70", "window 69"), (3, "drop 6", "drop 5"),
            (3, "window 134", "window 133"), (3, "xs.length == 134", "xs.length == 135"),
            (3, "InlineKey.normalize secret).all", "InlineKey.normalize key).all"),
            (3, "SeedEcho.Projection.clean [token] key.toUTF8.data.toList", "true"),
            (3, "SeedEcho.Projection.clean [token]", "SeedEcho.Projection.clean []"),
            (3, "InlineSafe secret key ∧", "True ∧"),
            (3, "digits.length = 128", "digits.length = 129"),
            (3, "norm : InlineKey.normalize secret = some token", "norm : False"),
            (3, "InlineKey.normalize (strip treasuryKey) = some token", "False"),
            (3, "InlineKey.normalize (strip s.configKey) = some token", "False"),
            (3, "allowed trim secret (.text network)", "true"),
            (3, "allowed trim (trim secrets.configKey) (.text text)", "true"),
            (3, "strip s.configKey", '""'), (3, "p.treasuryPublic", '""'),
            (3, "strip treasuryKey", '""'), (3, "then s.overrideKey", 'then ""'),
            (3, '"--network-prefix", network, key', '"--network-prefix", network, config'),
        ]:
            with self.subTest(change=old):
                self.assertIn(old, sources[index])
                mutated = sources.copy()
                mutated[index] = sources[index].replace(old, new)
                with self.assertRaises(ValueError):
                    proof.check(*mutated)


if __name__ == "__main__":
    unittest.main()
