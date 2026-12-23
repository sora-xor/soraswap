# SPDX-License-Identifier: Apache-2.0
"""Cross-check configured credential encodings and data spanning released fields."""
import base64
import json
import unittest
from unittest.mock import patch

from lean_test_support import build_lean_modules
from test_client_echo import evaluate
import test_profile_login as loader


def lean_string(value):
    return "String.ofList [" + ",".join(f"Char.ofNat {ord(ch)}" for ch in value) + "]"


class ProfileExposure(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        build_lean_modules("SoraSwap.ProfileExposure")

    def test_login_validation_and_bytes(self):
        cases = [("α", "🔑:secret"), ("a", "b:c"), ("a:b", "c"), ("", "pw"), ("a", ""),
                 (" user ", " "), ("a", ":"), ("a", "\x80"), ("名前", "秘密")]
        for code in [*range(32), 127]:
            cases.extend([("a" + chr(code), "b"), ("a", chr(code) + "b")])

        records, expected = [], []
        console = loader.console
        with (patch.object(console, "read_signer_config_secure") as read,
              patch.object(console, "resolve_network_id", return_value="sample-network"),
              patch.object(console, "derive_authority_from_public_key", return_value=("fixture", None))):
            for login, password in cases:
                read.return_value = loader.config(basic_auth={"web_login": login, "password": password})
                try:
                    pair = console.load_signer_binding("local", "fixture.toml", None,
                                                       source="explicit", repo_root=loader.ROOT).basic_auth
                except ValueError as error:
                    self.assertIn("basic_auth", str(error))
                    expected.append(False)
                else:
                    self.assertEqual(pair, (login, password))
                    expected.append(True)
                raw = (login + ":" + password).encode("utf-8")
                header = "Basic " + base64.b64encode(raw).decode("ascii")
                records.append(f"(({lean_string(login)}, {lean_string(password)}), "
                               f"{list(raw)}, {json.dumps(header)})")
        program = """
import SoraSwap.ProfileLogin
open SoraSwap
def cases : List (ProfileGuard.Login × Privacy.Bytes × String) := [
""" + ",\n".join(records) + """
]
#eval cases.map (fun (pair,_,_) => ProfileLogin.valid pair)
"""
        self.assertEqual(evaluate(program), expected)
        self.assertEqual(evaluate(program.split("#eval")[0] + """
#eval cases.all fun (pair,raw,header) =>
  ProfileLogin.bytes (some pair) == some raw &&
    ProfileProxy.authorization ⟨id,id,id⟩ (some pair) == some header
"""), True)

    def test_joint_observations(self):
        program = r"""
import SoraSwap.ProfileExposure
open SoraSwap
open ClientEcho (utf8)
def registry : ProfileGuard.Registry := [("reader",⟨none,some ("alice","AB")⟩)]
def selection : PrincipalPrivacy.Selection :=
  ⟨id,⟨id,id,id⟩,⟨none,none,["protected-memo"]⟩,[],["protected-memo"]⟩
def allow (s : String) (tail : List String) :=
  ProfileExposure.audit selection registry (utf8 s) (tail.map utf8)
#eval [
  allow "A" [],
  allow "" ["B"],
  allow "A" ["B"],
  allow "B" ["A"],
  allow "A" ["untouched", "B"],
  allow "A" ["\\u0042"],
  allow "\\u00" ["41B"],
  allow "protected-" ["memo"],
  allow "protected-" ["Memo"],
  allow "" ["AB"],
  allow "AB" [],
  allow "" ["ordinary"]
]
"""
        self.assertEqual(evaluate(program), [True, True, False, True, False, False,
                                             False, False, True, False, False, True])

    def test_key_split_at_each_byte_boundary(self):
        program = r"""
import SoraSwap.ProfileExposure
open SoraSwap
def seed : SigningBoundary.Seed := ⟨List.replicate 32 86,by simp⟩
def token := SigningKeys.encode .secret true seed
def idle : ProfileGuard.Registry := [("idle",⟨some token,none⟩)]
def selection (secret : Option String) : PrincipalPrivacy.Selection :=
  ⟨id,⟨id,id,id⟩,⟨secret,none,[]⟩,[],[]⟩
def protectedAt (n : Nat) :=
  let left := seed.val.take n
  let right := seed.val.drop n
  let check := ProfileExposure.audit (selection none) idle
  check left [] && check [] [right] &&
    !check left [right] && !ProfileExposure.audit (selection (some token)) [] left [right]
#eval (List.range 31).map (fun i => protectedAt (i+1))
"""
        self.assertEqual(evaluate(program), [True] * 31)


if __name__ == "__main__":
    unittest.main()
