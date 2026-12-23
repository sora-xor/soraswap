# SPDX-License-Identifier: Apache-2.0
"""Public Iroha account vectors and rejection cases for the Lean I105 codec."""
import json
import os
from pathlib import Path
import subprocess
import unittest
from unittest.mock import patch

from lean_test_support import build_lean_modules

ROOT = Path(__file__).resolve().parents[1]

# iroha_data_model/src/account/commitment.rs fixtures V1, V5 and V7.
# The checksum covers the bytes, so changing chains only changes the sentinel.
VECTORS = {
    "single": (
        bytes.fromhex("0401e8e885793cf8f8c9b48b2c06414ccadc8ca9490abe2fad797c796e0104e17753"
                      "6156d6a62d923013882c2307bc486e10"),
        "soraQｺK1ｽevヰhﾄヰKｱCﾀpFﾊsｾW3mヱSPJﾚqｦﾖｾB2ﾉｿWeﾔﾊhpﾒfQqﾓｷScｺｽｶdﾜﾖｽﾇﾂYQFBX1",
    ),
    "multisig": (
        bytes.fromhex("0c00b291ae61e5412a137f0f10381d4fb2e2c7c42357d7148425d204c390042ce0d4"
                      "d67682b13a50d03649f1ff5a86b7cc92"),
        "soraｶqQｺmJﾊVｼｸﾒxPwﾎmceｴｼ43ｹ1gWﾚdﾄXｦjｾizﾚﾉ2jﾀMzNFPﾓﾂBﾆkｶTXUseAUヱ694ABA",
    ),
    "protocol": (
        bytes.fromhex("1400c43571be6a78de4d2fc273cc6718008f0d8d55896059944e7ee646c33ac42f2b"
                      "05d98e4091debef1a984af56fb1dfed3"),
        "sora2FAkNjｱｱﾏaﾒ1mA5ﾉﾁヰ4eGﾊwpﾚﾊEuﾉｼｷcﾉCkﾃｿﾈﾌvvRﾇtﾈﾐfﾐヱ3ﾛTS3ﾆｵV1ヰﾎHWDX8Q",
    ),
}
CHAINS = {0: "dev", 369: "test", 753: "sora", 7: "n7", 42: "n42", 421: "n421",
          4217: "n4217", 65535: "n65535"}


def lean(program):
    result = subprocess.run(
        ["lake", "env", "lean", "-DwarningAsError=true", "--stdin"],
        cwd=ROOT / "formal", env={**os.environ, "LEAN_NUM_THREADS": "2"},
        input="""import SoraSwap.I105Readings
import Lean.Data.Json
open Lean SoraSwap.I105.Projection
def decoded (chain : UInt16) (s : String) :=
  (parse chain s).map (List.map UInt8.toNat)
""" + program, text=True, capture_output=True,
    )
    if result.returncode:
        raise AssertionError(result.stdout + result.stderr)
    return json.loads(result.stdout)


def malformed():
    raw, address = VECTORS["single"]
    payload = address[4:]
    return [
        "", "sora", payload, " " + address, address + " ", address + "@domain",
        "0x" + raw.hex(), "SORA" + payload, "ｓｏｒａ" + payload,
        "n753" + payload, "n0753" + payload, "n65536" + payload,
        "sora1" + payload, address[:-1], address[:-1] + "2", address + "1",
        address.replace("Q", "0", 1), address.replace("ｺ", "コ", 1),
        address.replace("ヰ", "ｲ", 1),
    ]


def invalid_ids():
    raw = VECTORS["single"][0]
    bad = [bytes([h, c]) + raw[2:] for h, c in
           [(4, 0), (12, 1), (20, 1), (5, 1), (6, 1), (28, 0), (36, 1)]]
    return bad + [raw[:-1], raw + b"\0"]


class I105Vectors(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        with patch.dict(os.environ, LEAN_NUM_THREADS="2"):
            build_lean_modules("SoraSwap.I105Readings")

    def test_public_accounts_and_chain_separation(self):
        cases = [(kind, chain, raw, prefix + address[4:])
                 for kind, (raw, address) in VECTORS.items() for chain, prefix in CHAINS.items()]
        inputs = ",\n".join(f"({chain}, {list(raw)}, {json.dumps(text, ensure_ascii=False)})"
                            for _, chain, raw, text in cases)
        results = lean(f"""
def chains : List UInt16 := {list(CHAINS)}
def cases105 : List (UInt16 × List UInt8 × String) := [{inputs}]
def check105 (item : UInt16 × List UInt8 × String) : Json :=
  let (chain, raw, text) := item
  Json.mkObj [("valid", toJson (valid raw)), ("encoded", toJson (render chain raw)),
    ("parsed", toJson (decoded chain text)),
    ("wrong", toJson (chains.all fun other => other == chain || (parse other text).isNone))]
#eval IO.println (toJson (cases105.map check105)).compress
""")
        for (kind, chain, raw, text), result in zip(cases, results, strict=True):
            with self.subTest(kind=kind, chain=chain):
                self.assertEqual(result, {"valid": True, "encoded": text, "parsed": list(raw), "wrong": True})

    def test_bad_text(self):
        texts = malformed()
        results = lean(f"""
def bad : List String := {json.dumps(texts, ensure_ascii=False)}
#eval IO.println (toJson (bad.map (decoded 753))).compress
""")
        for text, parsed in zip(texts, results, strict=True):
            with self.subTest(text=text):
                self.assertIsNone(parsed)

    def test_bad_account_bytes(self):
        # Recompute the checksum for each invalid header or curve, so the
        # rejection checks the account shape even with an intact checksum.
        bad = invalid_ids()
        results = lean(f"""
def invalid : List (List UInt8) := {[list(row) for row in bad]}
#eval IO.println (toJson (invalid.map fun raw =>
  (valid raw, (parse 753 (render 753 raw)).isNone))).compress
""")
        for value, result in zip(bad, results, strict=True):
            with self.subTest(raw=value.hex()):
                self.assertEqual(result, [False, True])

    def test_native_matches_canonical_parser(self):
        texts = [prefix + address[4:] for _, address in VECTORS.values()
                 for prefix in CHAINS.values()] + malformed()
        mismatches = lean(f"""
def chains : List UInt16 := {list(CHAINS)}
def samples : List String := {json.dumps(texts, ensure_ascii=False)}
def invalid : List (List UInt8) := {[list(row) for row in invalid_ids()]}
def mismatches := chains.flatMap fun chain =>
  (samples ++ invalid.map (render chain)).filterMap fun s =>
    if SoraSwap.I105Payload.Projection.native chain s == parse chain s &&
        SoraSwap.I105Readings.Projection.decode chain s == parse chain s
    then none else some (chain.toNat, s)
#eval IO.println (toJson mismatches).compress
""")
        self.assertEqual(mismatches, [])
