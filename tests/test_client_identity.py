"""Synthetic testnet profiles only. No Torii calls, account keys or real configuration."""
import binascii
from contextlib import redirect_stdout
import io
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import tomllib
import unittest
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
import check_client_identity as proof
import secure_client_config as client

CHAIN, NETWORK, NUMBER = proof.defaults(proof.COMMON.read_text())
DISC = int(NUMBER)
OTHER_LITERAL = "hash:" + "0" * 63 + "1"
OTHER = OTHER_LITERAL + f"#{binascii.crc_hqx(OTHER_LITERAL.encode(), 0xFFFF):04X}"


def lean_value(value):
    if value is None:
        return ".absent"
    if isinstance(value, str):
        return ".text " + json.dumps(value.strip().lower())
    if type(value) is int:
        return f".number ({value})"
    return ".other"


def as_lean(chain, inline, file, profile, explicit, retired):
    network = "none" if inline is None else "some " + json.dumps(inline)
    line = "none" if file is None else "some (" + json.dumps(file) + ").toList"
    env = "(fun _ => false)" if not retired else f"(fun key => key == {json.dumps(retired)})"
    account = f"⟨{lean_value(profile)}, {lean_value(explicit)}⟩"
    return f"(select taira {env} ⟨{json.dumps(chain)}, {network}, {line}, {account}⟩).isSome"


def cases():
    for profile, explicit in (
        ("taira", None), ("  TAIRA  ", DISC), (None, DISC), ("", DISC), ("  ", DISC),
        (None, None), ("minamoto", None), ("minamoto", DISC), ("taira", 753), ("unknown", DISC),
        ("taira", True), ("taira", 369.0), (False, DISC), ("taira", "369"), ("taira", 0),
        ("taira", 65536), (None, -1),
    ):
        yield CHAIN, NETWORK, None, profile, explicit, ""
    for inline, file in ((None, NETWORK + "\n"), (None, NETWORK), (NETWORK, NETWORK + "\n"),
                         (None, NETWORK + "\n\n"), (None, NETWORK + "\r\n"), (None, None), (OTHER, None),
                         (None, OTHER + "\n")):
        yield CHAIN, inline, file, "taira", None, ""
    yield "other-chain", NETWORK, None, "taira", None, ""
    for retired in ("SORASWAP_TESTNET_CHAIN_ID", "SORASWAP_TESTNET_CHAIN_DISCRIMINANT"):
        yield CHAIN, NETWORK, None, None, DISC, retired


class ClientIdentity(unittest.TestCase):
    def invoke(self, case, action, *, override=None):
        chain, inline, file, profile, explicit, retired = case
        with tempfile.TemporaryDirectory() as folder:
            path = Path(folder) / "synthetic.toml"
            lines = [f'chain = "{chain}"', 'torii_url = "https://example.invalid/"']
            if inline is not None:
                lines.append(f'network_id = "{inline}"')
            if file is not None:
                (path.parent / "identity").write_bytes(file.encode("ascii"))
                lines.append('network_id_file = "identity"')
            lines += ["[account]", 'private_key = "synthetic-secret"', 'public_key = "synthetic-public"']
            if profile is not None:
                lines.append("profile = " + json.dumps(profile))
            if explicit is not None:
                lines.append("chain_discriminant = " + json.dumps(explicit))
            path.write_text("\n".join(lines), encoding="utf-8")
            args = ["synthetic", "--repo-root", folder, "--public-env", "testnet",
                    "--taira-chain-id", CHAIN, "--taira-network-id", NETWORK,
                    "--taira-discriminant", NUMBER, *action, "--config", str(path)]
            env = {"CHAIN": "ignored", "SORASWAP_CHAIN_DISCRIMINANT": "753"}
            if retired:
                env[retired] = ""
            output = io.StringIO()
            stdin = io.TextIOWrapper(io.BytesIO(json.dumps(override or {}).encode()))

            def report(fd, line):
                self.assertEqual(fd, 1)
                return output.write(os.fsdecode(line))

            with (patch.dict(os.environ, env, clear=True), patch.object(sys, "argv", args),
                  patch.object(sys, "stdin", stdin), redirect_stdout(output),
                  patch.object(client.os, "write", side_effect=report),
                  patch.object(client, "create_owned_file", return_value="synthetic-path") as sink):
                try:
                    self.assertEqual(client.main(), 0)
                except client.ConfigError:
                    sink.assert_not_called()
                    self.assertEqual(output.getvalue(), "")
                    return None
                if action[0] == "inspect":
                    sink.assert_not_called()
                    return output.getvalue()
                sink.assert_called_once()
                self.assertEqual(output.getvalue(), "synthetic-path\n")
                return sink.call_args.args[0]

    def test_lean_and_python_testnet_paths_agree(self):
        inputs = list(cases())
        program = """import SoraSwap.ClientIdentity
open SoraSwap.ClientIdentity SoraSwap.ClientIdentity.Source
#eval [""" + ",\n".join(as_lean(*case) for case in inputs) + "]\n"
        result = subprocess.run(["lake", "env", "lean", "-DwarningAsError=true", "--stdin"],
                                cwd=ROOT / "formal", input=program, capture_output=True, text=True)
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        verdicts = json.loads(result.stdout)
        self.assertEqual(sum(verdicts), 6)
        for case, expected in zip(inputs, verdicts, strict=True):
            for mode in (["inspect"], ["inspect", "--format", "auth-toml"],
                         ["inspect", "--format", "curl"], ["private-key-file"], ["materialize"]):
                with self.subTest(case=case, mode=mode):
                    payload = self.invoke(case, mode)
                    self.assertEqual(payload is not None, expected)
                    if not expected:
                        continue
                    if mode == ["materialize"]:
                        data = tomllib.loads(payload.decode())
                        self.assertEqual((data["chain"], data["network_id"], data["account"]["chain_discriminant"]),
                                         (CHAIN, NETWORK, DISC))
                        self.assertEqual(data["account"]["private_key"], "synthetic-secret")
                    if mode == ["inspect"]:
                        data = json.loads(payload)
                        self.assertEqual((data["chain"], data["network_id"], data["chain_discriminant"]),
                                         (CHAIN, NETWORK, DISC))
                    if mode == ["private-key-file"]:
                        self.assertEqual(payload, b"synthetic-secret\n")

    def test_key_override_retains_identity_and_requires_the_same_guard(self):
        case = (CHAIN, None, NETWORK + "\n", "taira", None, "")
        override = {"private_key": "synthetic-override"}
        data = tomllib.loads(self.invoke(case, ["materialize"], override=override).decode())
        self.assertEqual((data["chain"], data["network_id"], data["account"]["chain_discriminant"]),
                         (CHAIN, NETWORK, DISC))
        self.assertEqual(data["account"]["private_key"], "synthetic-override")
        self.assertIsNone(self.invoke(("other", *case[1:]), ["materialize"], override=override))

    def test_direct_metadata_fallback(self):
        metadata = {"chain": CHAIN, "network_id": NETWORK, "chain_discriminant": None}
        with patch.dict(os.environ, {}, clear=True):
            client._validate_taira_identity({"profile": " TAIRA "}, metadata, CHAIN, NETWORK, DISC)
            for account in ({}, {"profile": "minamoto"}, {"chain_discriminant": DISC}):
                with self.assertRaises(client.ConfigError):
                    client._validate_taira_identity(account, metadata, CHAIN, NETWORK, DISC)

    def test_control_drift(self):
        source, shell, model = proof.CLIENT.read_text(), proof.COMMON.read_text(), proof.MODEL.read_text()
        proof.check(source, shell, model)
        for old, new in (
            ('"taira": 369', '"taira": 753'), ("type(explicit) is not int", "not isinstance(explicit, int)"),
            ("explicit != expected", "explicit == expected"), ("profile.strip().lower()", "profile.lower()"),
            ('encoded[:-1]', 'encoded.strip()'), ('if "network_id" in data:', 'if False:'),
            ('"chain_discriminant": discriminant', '"chain_discriminant": 369'),
            ('if name in os.environ', 'if os.environ.get(name)'),
            ('if chain != taira_chain_id', 'if chain == taira_chain_id'),
            ('if metadata["network_id"] != taira_network_id', 'if False'),
            ('strip().lower() != "taira"', 'strip().lower() == "taira"'),
            ('elif metadata["chain_discriminant"] != taira_discriminant', 'elif False'),
            ('{"inspect", "private-key-file"}', '{"inspect"}'),
            ('discriminant = taira_discriminant', 'discriminant = 753'),
            ('_validate_taira_identity(account, metadata, taira_chain_id, taira_network_id, taira_discriminant)',
             'pass'),
            ('_toml_string(network_id)', '_toml_string(chain)'),
        ):
            with self.subTest(fragment=old):
                self.assertIn(old, source)
                with self.assertRaises(ValueError):
                    proof.check(source.replace(old, new), shell, model)
        for old, new in ((NETWORK, OTHER), (CHAIN, "other"), ('DEFAULT="369"', 'DEFAULT="753"'),
                         ('--taira-chain-id "$SORASWAP_TESTNET_CHAIN_ID_DEFAULT"', '--taira-chain-id "$CHAIN"')):
            with self.subTest(shell=old):
                self.assertIn(old, shell)
                with self.assertRaises(ValueError):
                    proof.check(source, shell.replace(old, new), model)
        with self.assertRaises(ValueError):
            proof.check(source, shell, model.replace(NETWORK, OTHER))


if __name__ == "__main__":
    unittest.main()
