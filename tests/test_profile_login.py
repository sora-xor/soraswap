# SPDX-License-Identifier: Apache-2.0
"""Check the profile loader using synthetic dictionaries and in-memory source mutations."""
from pathlib import Path
import sys
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "scripts"))
import check_profile_login as proof
import serve_contract_console as console


SOURCE = proof.CONSOLE.read_text()
ROOT = Path("/unused")


def config(**extra):
    return {
        "account": {"public_key": "sample-public", "private_key": "sample-private"},
        "torii_url": "https://fixture.invalid/",
        **extra,
    }


class ProfileLogin(unittest.TestCase):
    def setUp(self):
        self.read = self.enterContext(patch.object(console, "read_signer_config_secure"))
        self.enterContext(patch.object(console, "resolve_network_id", return_value="sample-network"))
        self.enterContext(patch.object(console, "derive_authority_from_public_key",
                                       return_value=("sample-account", None)))

    def load(self, **fields):
        self.read.return_value = config(**fields)
        return console.load_signer_binding("local", "fixture.toml", None,
                                           source="explicit", repo_root=ROOT).basic_auth

    def test_exact_utf8_pair_and_first_colon(self):
        for user, password in (("a", "b:c"), ("名前", ":☆:🌱:"), (" x ", " : "), ("ü", "\u0080")):
            with self.subTest(user=user):
                actual = self.load(basic_auth={"web_login": user, "password": password})
                self.assertEqual(actual, (user, password))
                raw = f"{actual[0]}:{actual[1]}".encode("utf-8")
                self.assertEqual(raw.split(b":", 1), [user.encode(), password.encode()])
        # This would serialize to the same bytes as the first accepted pair.
        with self.assertRaisesRegex(ValueError, "basic_auth"):
            self.load(basic_auth={"web_login": "a:b", "password": "c"})
        self.assertIsNone(self.load())

    def test_table_and_both_nonempty_strings_required(self):
        auth = {"web_login": "user", "password": "sample-pass"}
        for invalid in (False, "auth", [], {}, {"web_login": "user"}, {"password": "sample-pass"},
                        {**auth, "extra": "field"}):
            with self.subTest(invalid=invalid), self.assertRaisesRegex(ValueError, "basic_auth"):
                self.load(basic_auth=invalid)
        for field in auth:
            for invalid in ("", 1, True, [], {}):
                with self.subTest(field=field, invalid=invalid), self.assertRaisesRegex(ValueError, "basic_auth"):
                    self.load(basic_auth={**auth, field: invalid})

    def test_controls_rejected_in_either_component(self):
        for field in ("web_login", "password"):
            for code in (*range(32), 127):
                auth = {"web_login": "user", "password": "sample-pass"}
                auth[field] += chr(code) + "tail"
                with self.subTest(field=field, code=code), self.assertRaisesRegex(ValueError, "basic_auth"):
                    self.load(basic_auth=auth)

    def test_registry_preserves_each_selected_pair(self):
        def read(path, environment, root):
            self.assertEqual(path.stem, environment)
            self.assertEqual(root, ROOT)
            return config(basic_auth={"web_login": environment, "password": "p:" + environment})

        self.read.side_effect = read
        candidates = {"local": ROOT / "ignored.toml", "custom": ROOT / "custom.toml"}
        with patch.object(console, "candidate_default_signer_configs", return_value=candidates), \
                patch.object(console, "config_supports_autodiscovery", return_value=True):
            profiles = console.build_signer_bindings(
                ROOT, {"local": "local.toml"}, {"guest": "guest-account"}, auto_discover=True)
        self.assertEqual({name: p.basic_auth for name, p in profiles.items()}, {
            "local": ("local", "p:local"), "custom": ("custom", "p:custom"), "guest": None,
        })
        self.assertEqual(self.read.call_count, 2)


class ProfileLoginSource(unittest.TestCase):
    def test_current_source(self):
        proof.check(SOURCE)

    def mutations(self, cases):
        start = SOURCE.index("def load_signer_binding(")
        for before, after in cases:
            with self.subTest(change=after):
                self.assertIn(before, SOURCE[start:])
                changed = SOURCE[:start] + SOURCE[start:].replace(before, after, 1)
                with self.assertRaises(ValueError):
                    proof.check(changed)

    def test_strict_validation_and_separator(self):
        self.mutations([
            ('config.get("basic_auth")\n    basic_auth:', 'config.get("other")\n    basic_auth:'),
            ("if basic_auth_cfg is not None:", "if basic_auth_cfg:"),
            ("set(basic_auth_cfg) !=", "set(basic_auth_cfg) <"),
            ('login = basic_auth_cfg.get("web_login")', 'login = basic_auth_cfg.get("password")'),
            ("not isinstance(login, str)", "False"),
            ("not isinstance(password, str)", "False"),
            ("or not login or", "or"),
            ("or not password:", ":"),
            ('":" in login or ', ""),
            ('":" in login or', '":" in login + password or'),
            ("ord(char) < 0x20", "ord(char) < 0x1F"),
            (" or ord(char) == 0x7F", ""),
            ("for char in login + password", "for char in password"),
            ("for char in login + password", "for char in login"),
        ])

    def test_binding_and_registry(self):
        self.mutations([
            ("basic_auth=None,", 'basic_auth=("fallback", "bad"),'),
            ("basic_auth = (login, password)", "basic_auth = (password, login)"),
            ("basic_auth = (login, password)", "basic_auth = (login, password.strip())"),
            ("chain_discriminant = resolve_account_discriminant(account)",
             "basic_auth = None\n    chain_discriminant = resolve_account_discriminant(account)"),
            ("basic_auth=basic_auth,", "basic_auth=None,"),
            ("signers[environment] = load_signer_binding(", 'signers["other"] = load_signer_binding('),
            ("config_path=config_path,", "config_path=None,"),
            ("return signers", "return {}"),
        ])

    def test_shadowing_and_binding_hooks(self):
        for code in ("ord = lambda _: 32", "from other import any", "SignerBinding = other",
                     "load_signer_binding = other", "SignerBinding.basic_auth = None"):
            with self.subTest(code=code), self.assertRaises(ValueError):
                proof.check(SOURCE + "\n" + code)
        with self.assertRaises(ValueError):
            proof.check(SOURCE.replace("class SignerBinding:",
                                       "class SignerBinding:\n    def __post_init__(self): pass", 1))


if __name__ == "____main__":
    unittest.main()
