# SPDX-License-Identifier: Apache-2.0
"""Compare server and Lean decisions using only synthetic credentials."""
import base64
import json
from pathlib import Path
import unittest
from urllib.parse import quote

from lean_test_support import build_lean_modules
from test_access_signers import ACTIVE, AUTH, IDLE, LITERAL, PUBLIC, binding, console
from test_client_echo import evaluate, lean_codec
from test_profile_credentials import basic, escaped, handler


PROGRAM = r"""
import SoraSwap.ProfileSettlement
import SoraSwap.ProfileReply
import SoraSwap.CredentialExamples

open SoraSwap
open ClientEcho (utf8)
open CredentialExamples (users fixture send)
open ProfileGuard (Registry)

def c : ResponseTokens.Codecs := ⟨id,id,id⟩
def env := ProfileHistory.name BrowserExample.delivery.sent
def signer := BrowserExample.delivery.sent.call.secret
def idle := SigningKeys.encode .secret true (fixture 86)
def registry : Registry :=
  [(env,⟨some signer,none⟩),("second",⟨some idle,none⟩),
    ("read",⟨none,some ("reader","sample-protected")⟩)]
def config (field : Privacy.Bytes) (login : Option Privacy.Bytes := none) :
    PrincipalAudit.Inputs users :=
  fun _ => ⟨c,fun _ => ⟨[],[],[],[],login⟩,fun _ => field⟩
def sent (r : Registry) (field : Privacy.Bytes) (login : Option Privacy.Bytes := none) :=
  ProfileHistory.audit r (config field login) [send]
def auth : Registry := [(env,⟨some signer,some ("name","selected-login")⟩)] ++ registry.tail
def msg := utf8 "selected-login"
def streamRegistry : Registry := [("idle",⟨none,some ("user","x\ny")⟩)]
def relay (last : UInt8) (written : Nat) :=
  (ProfileProxy.stream c streamRegistry "unbound"
    [⟨[120,10],true,2⟩,⟨[last,10],true,written⟩]).sent
def reply (body : String) (mime : Option String) (decoded : DecodedReply.Json) :=
  ProfileReply.accept c (ProfileGuard.members registry) none [("X-Iroha-Nonce","n-123")]
    .empty body mime decoded
def checks : List Bool := [
  sent registry SignedExample.payload,
  !sent registry ((fixture 86).val ++ [17]),
  !sent registry (utf8 "sample-protected"),
  !sent registry.tail SignedExample.payload,
  !sent [(env,⟨some idle,none⟩)] SignedExample.payload,
  !sent registry [] (some msg),
  sent auth [] (some (utf8 "name:selected-login")),
  !sent auth [] (some (utf8 "name:other")),
  !sent auth msg (some (utf8 "name:selected-login")),
  (ProfileProxy.forward c registry "unbound" "https://example.invalid" "" none).isSome,
  (ProfileProxy.forward c registry "unbound" "https://example.invalid/?p=sample%2Dprotected" "" none).isNone,
  (ProfileProxy.forward c registry "unbound" "https://example.invalid" "" (some (fixture 86).val)).isNone,
  !reply "ok" (some "sample-protected") .other,
  !reply "n-123" none .other,
  !reply "{}" none (.field "id" (.text "sample-protected") (.field "id" (.text "safe") .other)),
  reply "{\"id\":2}" (some "application/json") (.field "id" .other .other),
  relay 121 2 == [120,10],
  relay 122 2 == [120,10,122,10],
  relay 122 1 == [120,10,122]]
#eval checks
"""


class ProfileLean(unittest.TestCase):
    def test_browser_transfer_and_response(self):
        build_lean_modules("SoraSwap.ProfileSettlement", "SoraSwap.ProfileReply",
                           "SoraSwap.CredentialExamples")
        results = evaluate(PROGRAM)
        self.assertEqual(len(results), 19)
        self.assertEqual([i for i, passed in enumerate(results) if not passed], [])

    def test_browser_json_matches_lean(self):
        build_lean_modules("SoraSwap.ProfileProxy")
        cls, state = console.ContractConsoleHandler, console.ContractConsoleState
        profiles = {
            "active": binding("active", ACTIVE, LITERAL),
            "idle": binding("idle", IDLE),
            "alias": binding("alias", IDLE),
            "read": binding("read", basic=AUTH),
        }
        tokens, roster = [], []
        for p in profiles.values():
            secret, auth = "none", "none"
            if p.private_key:
                tokens.append(p.private_key)
                secret = "some " + json.dumps(p.private_key)
            if p.basic_auth:
                user, pwd = p.basic_auth
                header = basic(p.basic_auth)
                tokens.extend([pwd, f"{user}:{pwd}", header[6:], header])
                auth = f"some ({json.dumps(user)},{json.dumps(pwd)})"
            roster.append(f"⟨{secret},{auth}⟩")
        cases = [
            (PUBLIC.hex(), True), ("public id", True), (IDLE.hex()[:-1], True),
            (IDLE.hex().upper(), False), (escaped(IDLE.hex()), False),
            (base64.urlsafe_b64encode(b"prefix" + IDLE).rstrip(b"=").decode(), False),
            (basic(AUTH), False), (AUTH[1], False), (quote(AUTH[1], safe=""), False),
            (escaped(AUTH[1]), False), (LITERAL[1], False), (ACTIVE.hex(), False),
        ]
        bodies, delivered = [], []
        for value, expected in cases:
            h = handler(cls, state)
            h.server.state = state(Path("unused"), profiles)
            payload = {"ok": False, "error": value}
            body = json.dumps(payload, indent=2).encode()
            console.json_response(h, 400, payload)
            h.send_response.assert_called_once_with(400 if expected else 502)
            self.assertEqual(h.wfile.getvalue(), body if expected else b"")
            bodies.append(list(body))
            delivered.append(bool(h.wfile.getvalue()))
        program = f"""
import SoraSwap.ProfileProxy
open SoraSwap
def c : ResponseTokens.Codecs := {lean_codec(tokens)}
def allProfiles : List SignerAccess.Binding := [{','.join(roster)}]
def bodies : List Privacy.Bytes := {bodies}
#eval bodies.map fun b => !(ProfileProxy.deliver c allProfiles 400 b).2.isEmpty
"""
        self.assertEqual(evaluate(program), delivered)


if __name__ == "__main__":
    unittest.main()
