# SPDX-License-Identifier: Apache-2.0
"""Exercise the executable Lean projections on synthetic Python field and stream decisions."""
import base64
import json
import unittest

from lean_test_support import build_lean_modules
from test_access_signers import binding
from test_client_echo import evaluate, lean_codec
import secure_client_config as client
import serve_contract_console as console
import serve_trader_ui as trader


class FragmentFields(unittest.TestCase):
    def test_rendered_fields(self):
        build_lean_modules("SoraSwap.FragmentFields")
        token = "802620" + (b"u0041" + b"A" * 27).hex()
        text = r"\u0041\u0041" + "A" * 26
        rows = ["public", text, text[:-1], json.dumps({"note": text}),
                json.dumps({"note": text[:-1]}), token[6:].lower(), "802640" + "42" * 64]
        expected = [client.public_key_role_ok(s, token) for s in rows]
        self.assertEqual(expected, [True, False, True, False, True, False, False])
        login, password = auth = ("web", r"AB\uD83D\uDE0")
        joined = login + ":" + password
        encoded = base64.b64encode(joined.encode()).decode()
        codecs = lean_codec([token, password, joined, encoded, "Basic " + encoded])
        field = r"\\u0041\u0042\uD83D\uDE03"
        trials = [b"public", encoded.encode(), json.dumps([field]).encode(),
                  json.dumps([field.replace("0042", "0043")]).encode()]
        for raw in trials:
            try:
                console.require_json_basic_free(auth, raw)
            except OSError:
                expected.append(False)
            else:
                expected.append(True)
        self.assertEqual(expected[-4:], [True, False, False, True])
        program = f"""import SoraSwap.FragmentFields
open SoraSwap
def codecs : ResponseTokens.Codecs := {codecs}
def publicField := FragmentFields.metadata codecs id {json.dumps(token)}
def basic := FragmentFields.json codecs ⟨none,some ("web",{json.dumps(password)}),[]⟩
#eval [""" + ",\n".join([f"publicField {json.dumps(s)}" for s in rows] +
                           [f"basic {list(s)}" for s in trials]) + "]\n"
        self.assertEqual(evaluate(program), expected)

    def test_cross_line_history(self):
        build_lean_modules("SoraSwap.EventContinuation")
        seed = bytes([0]) + bytes(range(223, 254))
        signer = binding("sandbox", seed)
        token = "802620" + seed.hex()
        word = base64.urlsafe_b64encode(seed)
        hidden = br"\u006" + word[:1] + br"\u%04x" % word[1] + word[2:]
        head, rest = b"data: " + hidden[:28] + b"\n", hidden[28:] + b"\n"
        gap = br"\t" * 300 + b"\n"
        state = trader.checked_event_seeds(signer, (b"",) * 4, head)
        state = trader.checked_event_seeds(signer, state, gap)
        self.assertTrue(state[4:])
        with self.assertRaises(ValueError):
            trader.checked_event_seeds(signer, state, rest)
        trader.checked_event_seeds(signer, state, b"!" + rest)
        observed = evaluate(f"""import SoraSwap.EventContinuation
open SoraSwap EventContinuation
def codecs : ResponseTokens.Codecs := {lean_codec([token])}
def token := {json.dumps(token)}
def a : Privacy.Bytes := {list(head)}
def b : Privacy.Bytes := (List.replicate 300 [92,116]).flatten ++ [10]
def lastLine : Privacy.Bytes := {list(rest)}
def start : State := ⟨[],[]⟩
def mid := update start a
def finalState := update mid b
def extra : List Privacy.Bytes := {[list(t) for t in state[4:]]}
#eval [permit codecs token start [] a, permit codecs token mid a b,
       finalState.main == {list(state[3])},
       extra.all (fun t => finalState.extra.contains t),
       finalState.extra.all (fun t => extra.contains t),
       permit codecs token finalState (a ++ b) lastLine,
       permit codecs token finalState (a ++ b) (33 :: lastLine)]
""")
        self.assertEqual(observed, [True, True, True, True, True, False, True])

    def test_exact_debit_receipts(self):
        build_lean_modules("SoraSwap.CheckedDebits", "SoraSwap.SignedFunding")
        # The existing cover example pays its entire balance. A second
        # payment fails and contributes no rows. Credits cannot mask an
        # untagged debit or a different nonce on the observed sender.
        observed = evaluate("""import SoraSwap.CheckedDebits
import SoraSwap.SignedFunding
open SoraSwap SignedExample SignedFunding
def entry : AssetAccess.Entry := ⟨root,true,.anyone,.write .transfer⟩
def inputs : SignerJournal.Inputs context :=
  ⟨⟨id,id,id⟩,fun _ => ⟨[],[],[],[],none⟩,fun _ => payload⟩
def dirty : SignerJournal.Inputs context := {inputs with initial := fun _ => sk.val}
def pay := funding entry
def noTag : SignedHistory.Call 2 := {pay with tag := none}
def changeNonce (r : CanonicalRequest.Accepted) : CanonicalRequest.Accepted :=
  ⟨{r.val with nonce := [90]},
    r.property.networkSize,r.property.pathClean,by
      intro b hb
      change b ∈ ([90] : Privacy.Bytes) at hb
      obtain rfl := List.mem_singleton.mp hb
      decide⟩
def altered : SignedHistory.Call 2 := {pay with tag := some (changeNonce accepted)}
def debit := CheckedDebits.accept inputs channel 7 (0 : Fin 2) start
def before : SignedHistory.Call 2 :=
  ⟨⟨entry,allow,[⟨7,.transfer 0 1 1⟩]⟩,none⟩
def refund : SignedHistory.Call 2 :=
  ⟨⟨entry,allow,[⟨7,.transfer 1 0 1⟩]⟩,none⟩
def burn : SignedHistory.Call 2 := ⟨⟨entry,allow,[⟨7,.burn 0 1⟩]⟩,none⟩
#eval [debit [pay], debit [noTag], debit [altered], debit [pay,noTag],
       debit [before,refund,pay], debit [burn],
       CheckedDebits.accept dirty channel 7 0 start [pay],
       CheckedDebits.accept inputs channel 7 1 start [noTag],
       CheckedDebits.accept inputs channel 8 0 start [noTag]]
""")
        self.assertEqual(observed, [True, False, False, True, False, False, False, True, True])
