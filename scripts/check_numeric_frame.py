#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Check V1 numeric argument frames against selected Iroha sources and public fixtures.

Reconstruct each positive fixture with independent standard-library arithmetic.
The pins cover source regions. Compiler behavior, accelerated CRC kernels,
native allocation and the outer record codec remain external.
"""
import argparse
from hashlib import blake2b, sha256
import json
from pathlib import Path
import re

from check_argument_source import one

DEFAULT = Path(__file__).resolve().parents[1] / "formal" / "SoraSwap"
GOLDEN = "fixtures/numeric_v1_golden.json"
REVIEWED = {
    "mantissa": "17c5b453e8d21ad8292c50eb54a53438332ce34f9125d0be8fa63df23b1f274f",
    "numbers": "25555e7eae11305a6d890dd17b46f931b0a1baf926dc9222bb8232995d6d6d3c",
    "identity": "5edf0027a82254f2691d10df92284fc7fa16021aa78af0e32cd968c1d0b7b4f3",
    "header": "4cd83046d7c8478d0728f38df4d8d32ffe7bcdbc151c278909c513a7029fd5cd",
    "crc": "278d56944e39217e924bba780fcdcfc12dedd25d6119d6b18e3780d6145d4c43",
    "envelopes": "62b8c1051643e4b34aca33f80ff98f4b653db9aed02d8e0fdca9cf1a7b4116e0",
    "arguments": "fc8420f8509d538a55b61545eb8c0f4a00b5806ad87c9c8f1c70eb727e954d28",
}


def sources(iroha: Path) -> dict[str, str]:
    crates = iroha / "crates"
    paths = {
        "big": "iroha_primitives/src/bigint", "num": "iroha_primitives/src/numeric",
        "abi": "iroha_primitives/src/numeric_abi", "crypto": "iroha_crypto/src/hash",
        "core": "norito/src/core", "fixed": "norito/src/core/fixed_frame",
        "crc": "norito/src/core/simd_crc64", "schema": "norito/src/schema/identity",
        "pointers": "ivm_abi/src/pointer_abi", "tlv": "ivm_abi/src/numeric_tlv",
        "args": "ivm_abi/src/arguments", "entry": "iroha_data_model/src/smart_contract/entrypoint",
        "transaction": "iroha_data_model/src/transaction/executable",
    }
    return {name: (crates / f"{file}.rs").read_text(encoding="utf-8") for name, file in paths.items()}


def reviewed(src: dict[str, str]) -> dict[str, str]:
    def functions(key, names):
        return "\n".join(one(src[key], rf"^(?:pub(?:\(\w+\))? )?(?:const )?fn {name}[<(].*?^\}}$")
                         for name in names.split())

    def constants(key, names):
        return "\n".join(one(src[key], rf"^ *(?:pub )?const {name}: [^\n]+;$") for name in names.split())

    abi, core, entry = src["abi"], src["core"], src["entry"]
    return {
        "mantissa": "\n".join([
            constants("num", "MAX_MANTISSA_BITS MAX_MANTISSA_BYTES MAX_DECIMAL_SCALE"),
            functions("big", "signed_twos_byte_len"),
            one(src["big"], r"^    pub fn twos_byte_len\(.*?^    \}$"),
            one(src["big"], r"^    pub fn to_twos_bytes\(.*?^    \}$"),
            one(src["big"], r"^impl SerializePayload for BigInt \{.*?^\}$"),
        ]),
        "numbers": "\n".join([
            one(abi, r"^pub const INT_SCHEMA_NAME_V1: .*?^pub const MAX_QUANTITY_FRAME_BYTES_V1: [^\n]+;$"),
            one(abi, r"^macro_rules! numeric_schema_identity \{.*?^numeric_schema_identity! \{.*?^\}$"),
            *(one(abi, rf"^    pub fn prepare_frame\(value: &{kind}\).*?^    \}}$")
              for kind in ("BigInt", "Numeric", "Quantity")),
            one(abi, r"^impl PreparedNumericFrameV1<.*?^impl NumericFrameSourceV1<.*?^\}$"),
            functions("abi", "validated_int_mantissa_len serialize_int_body serialize_scaled_body encode_numeric_frame encode_frame "
                      "validate_frame_header validate_frame decode_int_body decode_scaled_body_observed"),
        ]),
        "identity": "\n".join([
            constants("core", "TYPE_NAME_SCHEMA_HASH_DOMAIN"),
            functions("core", "schema_hash_with_domain type_name_schema_hash_from_bytes schema_hash_for_name"),
            functions("schema", "frame_hash uncached_frame_hash"),
        ]),
        "header": "\n".join([
            constants("core", "MAGIC VERSION_MAJOR VERSION_MINOR VERSION_MINOR_DENSE SIZE "
                      "DENSE_LAYOUT_CODE DENSE_LAYOUT_BIT"),
            one(core, r"^pub enum Compression \{.*?^\}$"),
            one(core, r"^    pub fn new\(schema: .*?^    \}$"),
            one(core, r"^    fn write\(&self, mut w: impl Write\).*?^    \}$"),
            functions("core", "frame_bare_with_header_flags write_bare_frame_with_header_flags "
                      "payload_padding_for payload_alignment_padding_for payload_alignment_padding_for_align "
                      "archived_payload_align is_dense_layout_code crc64"),
            # Fixed frames now share layout selection and padding with the generic writer.
            one(core, r"^    pub\(crate\) fn set_layout_code\(.*?^    \}$"),
            one(core, r"^    fn write_padded<.*?^    \}$"),
            functions("core", "write_padding"),
            functions("fixed", "write_bare_frame"),
        ]),
        "crc": "\n".join([
            constants("crc", "POLY POLY_REFLECTED INIT"),
            one(src["crc"], r"^static TABLES: [^\n]+;$"),
            functions("crc", "crc64_fallback hardware_crc64 selected_update build_tables update_table"),
        ]),
        "envelopes": "\n".join([
            one(src["pointers"], r"^pub enum PointerType \{.*?^\}$"),
            one(src["pointers"], r"^    pub fn from_u16\(.*?^    \}$"),
            functions("pointers", "encode_tlv validate_tlv_bytes"),
            constants("tlv", "OUTER_HEADER_BYTES OUTER_HASH_BYTES"),
            functions("tlv", "encode_envelope encode_int encode_decimal encode_quantity"),
            constants("crypto", "LENGTH"),
            one(src["crypto"], r"^    pub fn new\(bytes: .*?^    \}$"),
            one(src["crypto"], r"^    pub fn prehashed\(.*?^    \}$"),
            one(src["crypto"], r"^type Blake2b256 = [^\n]+;$"),
            functions("crypto", "finalize_blake2b"),
        ]),
        "arguments": "\n".join([
            functions("args", "decode_int decode_numeric decode_canonical_string encode_leaf_atom "
                      "decode_argument_node decode_argument_value argument_record_from_json_detailed "
                      "encode_argument_record_from_json_detailed"),
            one(entry, r"^pub const ENTRYPOINT_ARGUMENT_SCHEMA_HASH_DOMAIN_V1: .*?;$"),
            constants("transaction", "MAX_CONTRACT_ARGUMENT_RECORD_BYTES"),
            one(entry, r"^pub const MAX_ENTRYPOINT_BOUNDARY_BYTES: .*?;$"),
            constants("entry", "MAX_ENTRYPOINT_ARGUMENT_RECORD_BYTES MAX_ENTRYPOINT_ARGUMENTS "
                      "MAX_ENTRYPOINT_ARGUMENT_WORDS"),
            one(entry, r"^    pub const fn is_pointer\(.*?^    \}$"),
            functions("entry", "entrypoint_argument_schema_hash_v1 entrypoint_atom_word_kind"),
            one(entry, r"^pub struct EntrypointArgumentRecordV1 \{.*?^\}$"),
            one(entry, r"^impl EntrypointArgumentSchemaV1 \{.*?^\}$"),
        ]),
    }


def check(src: dict[str, str]) -> None:
    actual = {name: sha256(text.encode()).hexdigest() for name, text in reviewed(src).items()}
    if actual != REVIEWED:
        changed = [k for k in actual.keys() | REVIEWED.keys() if actual.get(k) != REVIEWED.get(k)]
        raise ValueError(f"review numeric frame sources for {', '.join(sorted(changed))}")


def crc64(data: bytes) -> int:
    """CRC-64/XZ, bit by bit, with the reflected ECMA polynomial."""
    mask = (1 << 64) - 1
    state = mask
    for byte in data:
        state ^= byte
        for _ in range(8):
            state = (state >> 1) ^ (0xC96C5795D7870F42 if state & 1 else 0)
    return state ^ mask


# Fix the intended cases independently of the fixture and Lean sources.
EDGE = 2**511
CASES = (
    ("int_zero", 0, None), ("int_127", 127, None), ("int_128", 128, None),
    ("int_neg_128", -128, None), ("int_neg_129", -129, None),
    ("int_2_pow_63_minus_1", 2**63 - 1, None), ("int_2_pow_63", 2**63, None),
    ("int_min", -EDGE, None), ("int_max", EDGE - 1, None),
    ("decimal_zero", 0, 0), ("decimal_min", -EDGE, 0), ("decimal_max", EDGE - 1, 0),
    ("decimal_neg_1_25", -125, 2), ("decimal_scale_28", 1, 28),
    ("quantity_zero", 0, 0), ("quantity_1_25", 125, 2),
    ("quantity_max", EDGE - 1, 0), ("quantity_scale_28", 1, 28),
)


def vector(name: str, m: int, scale: int | None) -> dict:
    kind = name.split("_", 1)[0]
    tag = {"quantity": 16, "int": 17, "decimal": 18}[kind]
    canonical = str(m)
    if scale:
        digits = str(abs(m)).zfill(scale + 1)
        canonical = ("-" if m < 0 else "") + digits[:-scale] + "." + digits[-scale:]
    # Select the narrowest signed byte width, with an empty mantissa for zero.
    width = 0 if m == 0 else next(n for n in range(1, 65) if -256**n <= 2*m < 256**n)
    body = width.to_bytes(4, "little") + m.to_bytes(width, "little", signed=True)
    if scale is not None:
        body += bytes([scale])
    nominal = f"iroha.numeric.{kind.title()}ValueV1".encode()
    schema = sha256(b"norito:v1:type-name\0" + nominal).digest()[:16]
    frame = (b"NRT0\0\0" + schema + b"\0" + len(body).to_bytes(8, "little")
             + crc64(body).to_bytes(8, "little") + b"\0" + body)
    digest = bytearray(blake2b(frame, digest_size=32).digest())
    digest[-1] |= 1
    envelope = tag.to_bytes(2, "big") + b"\1" + len(frame).to_bytes(4, "big") + frame + digest
    return {"id": name, "kind": kind, "canonical": canonical, "mantissa": str(m), "scale": scale,
            "body_hex": body.hex(), "frame_hex": frame.hex(), "envelope_hex": envelope.hex()}


def statement(row: dict) -> str:
    kind = "integer" if row["kind"] == "int" else row["kind"]
    return (f'theorem {row["id"]} : sample .{kind} ({row["mantissa"]}) {row["scale"] or 0}\n'
            f'    "{row["canonical"]}" "{row["body_hex"]}"\n'
            f'    "{row["frame_hex"]}"\n'
            f'    "{row["envelope_hex"]}" = true := by decide +kernel')


def compare(golden: dict, lean: str) -> None:
    expected = [vector(*case) for case in CASES]
    if (golden.get("format") != "iroha.numeric.v1" or golden.get("signed_bits") != 512
            or golden.get("maximum_scale") != 28 or golden.get("valid") != expected):
        raise ValueError("numeric fixture differs from the 18 reconstructed frames")
    names = re.findall(r"^theorem\s+(\w+)", lean, re.M)
    if names != [r["id"] for r in expected]:
        raise ValueError("review numeric vector declarations")
    for row in expected:
        actual = one(lean, rf'^theorem {row["id"]} [^\n]*(?:\n[ \t]+[^\n]*)*')
        if actual != statement(row):
            raise ValueError(f'review numeric vector {row["id"]}')


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("iroha", type=Path)
    parser.add_argument("--vectors", type=Path, default=DEFAULT, help="formal/SoraSwap directory")
    args = parser.parse_args()
    try:
        check(sources(args.iroha))
        compare(json.loads((args.iroha / GOLDEN).read_text(encoding="utf-8")),
                (args.vectors / "NumericVectors.lean").read_text(encoding="utf-8"))
    except (OSError, ValueError) as exc:
        parser.exit(1, f"{exc}\n")
    print("Checked numeric frame sources and all 18 V1 bodies, frames and pointer envelopes.")


if __name__ == "__main__":
    main()
