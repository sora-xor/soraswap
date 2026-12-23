#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Pin selected V1 number decoders and compare synthetic scalar strings with Lean.

Inputs are decoded JSON strings. These checks assume the caller supplies
the intended leaf and exclude error precedence, resource limits and transport.
"""
import argparse
from hashlib import sha256
import json
from pathlib import Path
import re
import subprocess
import tempfile

from check_exact_pips import ROOT, functions, single
from check_native_quantities import definitions, statements

REVIEWED = {
    "model": "4766d6d50757b617739a217c5b67fc0a700521117c11207c14d9bd1c96b7eed3",
    "arguments": "91f9be4fd148b024da807bebd783d00272834c9af420a4bc5af316c3a3522d66",
    "integer": "6bf1f54373cb2c53687e6fc683cb6fc3f175ae5380ba2f4b88fbfb58abda36a1",
    "decimal": "aedc60f3773fadc511b832af593e54a0df51abd684f73c9f0485decde9cd3697",
    "frames": "baf09add129d020354e0221811271bc23074fd20d7bd4997fb35fa30b02f51a2",
}


def sources(iroha: Path) -> dict[str, str]:
    ivm = iroha / "crates/ivm_abi/src"
    primitives = iroha / "crates/iroha_primitives/src"
    return {
        "model": (ROOT / "formal/SoraSwap/AssetNumber.lean").read_text(),
        "scale": (ROOT / "formal/SoraSwap/LedgerScale.lean").read_text(),
        "arguments": (ivm / "arguments.rs").read_text(),
        "tlv": (ivm / "numeric_tlv.rs").read_text(),
        "bigint": (primitives / "bigint.rs").read_text(),
        "numeric": (primitives / "numeric.rs").read_text(),
        "scan": (primitives / "numeric/prepared_numeric.rs").read_text(),
        "frame": (primitives / "numeric_abi.rs").read_text(),
    }


def reviewed(s: dict[str, str]) -> dict[str, str]:
    model, args = s["model"], s["arguments"]
    big, num, frame = s["bigint"], s["numeric"], s["frame"]
    return {
        "model": "\n".join([
            single(model, r"^abbrev Fits [^\n]+$"),
            definitions(model, "digits signed integer parts magnitude render decimal quantity"),
            definitions(s["scale"], "AtScale"),
            statements(model, "signed_repr integer_exact integer_unique decimal_exact decimal_unique "
                       "quantity_decimal quantity_exact quantity_scale quantity_unique integer_repr "
                       "decimal_repr quantity_repr limits fractions rejected"),
            single(model, r"^theorem one [^\n]+$"),
        ]),
        "arguments": "\n".join([
            *functions(args, "decode_int decode_numeric"),
            single(args, r"^fn encode_leaf_atom\(.*?(?=^        EntrypointValueKindV1::Bool =>)"),
            single(args, r"^                    EntrypointValueTypeNodeV1::Leaf\(kind\) => \{.*?^                    \}$"),
            *functions(args, "decode_argument_value argument_record_from_json_detailed"),
            *functions(s["tlv"], "encode_int encode_decimal encode_quantity"),
        ]),
        "integer": "\n".join([
            single(big, r"^pub const MAX_BITS: [^\n]+;$"),
            single(big, r"^pub const MAX_ENCODED_BYTES: [^\n]+;$"),
            single(big, r"^impl core::str::FromStr for BigInt \{.*?^\}$"),
            single(big, r"^impl fmt::Display for BigInt \{.*?^\}$"),
            *functions(big, "is_negative twos_byte_len from_inner", methods=True),
            *functions(big, "signed_twos_byte_len"),
        ]),
        "decimal": "\n".join([
            *(single(num, rf"^(?:pub )?const {key}: [^\n]+;$") for key in (
                "MAX_MANTISSA_BITS", "MAX_MANTISSA_BYTES", "MAX_DECIMAL_SCALE",
                "MAX_QUANTITY_MANTISSA_DECIMAL_DIGITS")),
            single(num, r"^impl core::str::FromStr for Numeric \{.*?^\}$"),
            single(num, r"^impl core::fmt::Display for Numeric \{.*?^\}$"),
            single(s["scan"], r"^impl DecimalParts \{.*?^\}$"),
            single(s["scan"], r"^pub\(super\) fn parse_ordinary\(.*?^\}$"),
            *functions(s["scan"], "scan_decimal fits_signed"),
            *functions(num, "try_new_raw canonicalize_decimal try_from_numeric from_canonical_numeric", methods=True),
            *functions(num, "fmt_numeric_decimal canonical_decimal_from_unbounded_observed "
                       "quotient_remainder finalize_bigint_observed mantissa_fits_numeric_domain"),
        ]),
        "frames": "\n".join([
            *functions(frame, "validated_int_mantissa_len"),
            *functions(frame, "try_from_numeric", methods=True),
            *(functions(single(frame, rf"^impl {kind}ValueV1 \{{.*?^\}}$"),
                        "prepare_frame", methods=True)[0] for kind in ("Int", "Decimal", "Quantity")),
        ]),
    }


def check(s: dict[str, str]) -> None:
    for name, text in reviewed(s).items():
        if sha256(text.encode()).hexdigest() != REVIEWED[name]:
            raise ValueError(f"review {name} against AssetNumber.lean")


def oracle(raw: str) -> str:
    """Independent grammar and exact integer arithmetic. Columns are int, decimal, quantity."""
    rejected = "- - -"
    if raw == "-0" or not re.fullmatch(r"-?(?:0|[1-9][0-9]*)(?:\.[0-9]{0,27}[1-9])?", raw):
        return rejected
    whole, point, fraction = raw.partition(".")
    mantissa = int(whole + fraction)
    if not -(2**511) <= mantissa < 2**511:
        return rejected
    units = mantissa * 10**(28 - len(fraction))
    return f"{'-' if point else mantissa} {units} {units if units >= 0 else '-'}"


def cases() -> list[str]:
    samples = [
        "", ".", "-", "+", "+1", " 1", "1 ", "1\n", "2\t", "-0", "00", "01", "-01",
        "0.0", ".1", "1.", "-.1", "1..2", "1.00", "1.01", "1.010", "01.2", "-0.001",
        "1e3", "1E-3", "0xA", "1_000", "1,2", "２", "١", "−1", "0", "1", "-7", "1.25",
        "0." + "0"*27 + "1", "0." + "0"*28 + "1", "0." + "1"*29, "9"*1280,
    ]
    edge = 2**511
    for scale in range(29):
        for m in (1, 9, 101, 2**127 - 1, 2**128, edge - 1, edge, edge + 1):
            ds = str(m).zfill(scale + 1)
            value = ds if not scale else ds[:-scale] + "." + ds[-scale:]
            samples.extend([value, "-" + value])
    return list(dict.fromkeys(samples))


def lean(samples: list[str]) -> list[str]:
    program = """import SoraSwap.AssetNumber
open SoraSwap.AssetNumber
def showResult {α : Type} [ToString α] (v : Option α) := (v.map toString).getD "-"
def report (s : String) : IO Unit :=
  IO.println (String.intercalate " " [showResult (integer s), showResult (decimal s), showResult (quantity s)])
#eval (""" + json.dumps(samples, ensure_ascii=False) + """ : List String).forM report
"""
    return subprocess.check_output(
        ["lake", "env", "lean", "-DwarningAsError=true", "--stdin"],
        cwd=ROOT / "formal", text=True, input=program).splitlines()


def rust(iroha: Path, primitives: Path, samples: list[str]) -> list[str]:
    with tempfile.TemporaryDirectory() as folder:
        exe = Path(folder) / "asset_numbers"
        subprocess.run(["rustc", "--edition=2024", "-L", f"dependency={primitives.parent}",
                        "--extern", f"iroha_primitives={primitives}", str(ROOT / "tests/asset_numbers.rs"),
                        "-o", str(exe)], cwd=iroha, check=True)
        return subprocess.check_output([str(exe)], text=True, input="\0".join(samples) + "\0").splitlines()


def compare(samples: list[str], rows: list[str]) -> None:
    if not samples or len(samples) != len(rows):
        raise ValueError("missing or extra numeric observations")
    for sample, row in zip(samples, rows, strict=True):
        if row != oracle(sample):
            raise ValueError(f"numeric mismatch for {sample!r}: {row} != {oracle(sample)}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("iroha", type=Path)
    parser.add_argument("--primitives", type=Path, help="also test a prebuilt iroha_primitives rlib")
    args = parser.parse_args()
    check(sources(args.iroha))
    samples = cases()
    compare(samples, lean(samples))
    print(f"Checked numeric source projections and {len(samples)} Lean scalar spellings.")
    if args.primitives:
        compare(samples, rust(args.iroha, args.primitives.resolve(), samples))
        print(f"Checked {len(samples)} synthetic spellings with the selected Rust primitives.")


if __name__ == "__main__":
    main()
