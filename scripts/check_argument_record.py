#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Compare Kotodama scalar argument schemas and numeric records with Norito sources.

Reconstruct Iroha's public mixed fixture and three SoraSwap examples.
The source pins and finite byte comparisons complement the Lean proofs.
Successful artifact admission, native execution and VM behavior remain external.
"""
import argparse
from hashlib import blake2b, sha256
import json
from pathlib import Path
import re

import check_numeric_frame as numeric
from check_argument_source import one
from check_numeric_frame import crc64, vector

DEFAULT = Path(__file__).resolve().parents[1] / "formal" / "SoraSwap"
GOLDEN = "fixtures/kotodama/entrypoint_argument_record_v1.json"
SIGNATURES = "695d2ae2874078199f9d869da5db1b7636cfe5bfc50f3dcc1f50f43d763e7f05"
KINDS = {"integer": 0, "decimal": 1, "quantity": 2, "name": 6, "account": 7, "asset": 8, "domain": 10}
NUMERIC = {"integer", "decimal", "quantity"}
SHARED = (("count", 0), ("exact_int", 0), ("exact_decimal", 1), ("exact_quantity", 2),
          ("active", 3), ("memo", 4), ("digest", 13))
RESERVE = "cover.policy_manager.fund_reserve"
POLICY = "cover.policy_manager.register_policy"
CASES = (
    ("reserve", RESERVE, {"amount": "1"}),
    ("policy", POLICY, {"lower_bound": "1", "upper_bound": "2", "payout_amount": "3",
                        "term_slots": "50", "breach_duration_slots": "2", "required_observations": "4",
                        "covered_notional": "5", "premium_paid": "1"}),
    ("wide", RESERVE, {"amount": str(2**511 - 1)}),
)


def marked(data: bytes) -> bytes:
    digest = bytearray(blake2b(data, digest_size=32).digest())
    digest[-1] |= 1
    return bytes(digest)


def part(data: bytes) -> bytes:
    """Unsigned LEB128 byte count followed by the field or element."""
    n = len(data)
    prefix = bytearray()
    while n >= 128:
        prefix.append(128 | (n & 127))
        n >>= 7
    return bytes(prefix) + bytes([n]) + data


def sequence(items: list[bytes]) -> bytes:
    return len(items).to_bytes(8, "little") + b"".join(map(part, items))


def frame(name: str, body: bytes) -> bytes:
    identity = f"iroha_data_model::smart_contract::entrypoint::EntrypointArgument{name}V1"
    tag = sha256(b"norito:v1:type-name\0" + identity.encode()).digest()[:16]
    return (b"NRT0\0\0" + tag + b"\0" + len(body).to_bytes(8, "little")
            + crc64(body).to_bytes(8, "little") + b"\2" + body)


def schema(params: tuple) -> tuple[bytes, bytes]:
    if not params:
        raise ValueError("empty calls omit the schema and record")
    fields = []
    for key, kind in params:
        leaf = b"\5\0\0\0" + part(kind.to_bytes(4, "little"))
        fields.append(part(part(key.encode())) + part(part(sequence([leaf]))))
    encoded = frame("Schema", part(sequence(fields)))
    return encoded, marked(b"KOTODAMA_ENTRYPOINT_ARGUMENT_SCHEMA_V1\0" + encoded)


def pointer(raw: bytes) -> bytes:
    return b"\2\0\0\0" + part(len(raw).to_bytes(8, "little") + raw)


def record(params: tuple, atoms: list[bytes]) -> tuple[bytes, bytes, bytes]:
    if len(atoms) != len(params):
        raise ValueError("expected one atom per scalar parameter")
    encoded, digest = schema(params)
    return encoded, digest, frame("Record", part(digest) + part(sequence(atoms)))


def number(kind: str, text: str) -> bytes:
    scale = None if kind == "integer" else len(text.partition(".")[2])
    name = "int" if kind == "integer" else kind
    row = vector(name, int(text.replace(".", "")), scale)
    if kind not in NUMERIC or text != row["canonical"]:
        raise ValueError("review numeric sample spelling")
    return pointer(bytes.fromhex(row["envelope_hex"]))


def shared(golden: dict) -> tuple[bytes, bytes, bytes]:
    def blob(data):
        return pointer(b"\0\6\1" + len(data).to_bytes(4, "big") + data + marked(data))

    params = [{"name": k, "type": t} for (k, _), t in zip(
        SHARED, ("int", "int", "decimal", "quantity", "bool", "string", "bytes"), strict=True)]
    payload = {"count": "-7", "exact_int": str(2**200), "exact_decimal": "-12345678901234567890.125",
               "exact_quantity": "12345678901234567890." + "0"*27 + "1",
               "active": True, "memo": "kotodama-v1", "digest": "0x000102feff"}
    atoms = [number("integer" if p["type"] == "int" else p["type"], payload[p["name"]])
             for p in params[:4]]
    atoms += [b"\1\0\0\0" + part(b"\1"), blob(payload["memo"].encode()),
              blob(bytes.fromhex(payload["digest"][2:]))]
    encoded, digest, data = record(SHARED, atoms)
    if (golden["fixture_version"] != 1 or golden["codec"] != "EntrypointArgumentRecordV1"
            or golden["generator"] != "ivm_abi::arguments::encode_argument_record_from_json"
            or golden["contract"]["parameters"] != params or golden["torii_boundary"]["payload"] != payload
            or golden["entrypoint_argument_schema_v1"]["norito_hex"] != encoded.hex()
            or golden["entrypoint_argument_schema_v1"]["schema_hash_hex"] != digest.hex()
            or golden["entrypoint_argument_record_v1"]["norito_hex"] != data.hex()):
        raise ValueError("review shared argument record fixture")
    return encoded, digest, data


def live(params: tuple, inputs: dict) -> tuple[bytes, bytes, bytes]:
    if not params or {name for name, _ in params} != inputs.keys() or any(t not in NUMERIC for _, t in params):
        raise ValueError("expected nonempty matching numeric arguments")
    return record(tuple((k, KINDS[t]) for k, t in params), [number(t, inputs[k]) for k, t in params])


def signatures(text: str) -> dict:
    if sha256(text.encode()).hexdigest() != SIGNATURES:
        raise ValueError("review the generated asset signature list")
    entries = re.findall(r'^  ⟨"([^"]+)", \[(.*?)\]⟩', text, re.M | re.S)
    return {root: tuple(re.findall(r'⟨"([^"]+)", \.([a-z]+)⟩', args)) for root, args in entries}


def render(roots: dict, fixture: tuple) -> str:
    lines = ["/- SPDX-License-Identifier: Apache-2.0 -/", "import SoraSwap.RecordSamples", "",
             "/-! Public Iroha argument-record fixture and numeric SoraSwap samples. -/",
             "namespace SoraSwap.RecordVectors", "", "open RecordSamples (fixture live)", "",
             "set_option maxRecDepth 16384", "set_option maxHeartbeats 5000000",
             "set_option exponentiation.threshold 512", ""]

    def theorem(name, expression, data):
        lines.append(f"theorem {name} : {expression}")
        lines.extend("    [" + ",".join(str(x) for x in b) + "]" for b in data)
        lines[-1] += " = true := by decide +kernel"
        lines.append("")

    theorem("shared", "fixture", fixture)
    for name, root, inputs in CASES:
        args = ",".join(f'("{k}","{v}")' for k, v in inputs.items())
        theorem(name, f'live "{root}"\n    [{args}]', live(roots[root], inputs))
    return "\n".join([*lines, "end SoraSwap.RecordVectors", ""])

# SHA-256 over the ordered lines below, checked separately with the Norito
# derives on equivalent scalar types and the same declared frame identities.
# The 31 numeric rows set every mantissa to the signed V1 maximum at scale 0.
LAYOUTS = "510d7f62084a2b5fac46495f71a46632484c28080007c717220c031bab918782"


def inventory(roots: dict) -> None:
    rows, numeric_shapes, shapes = [], set(), set()
    fields = numeric_count = 0
    for root, params in roots.items():
        if not params:
            continue
        keys = {k for k, _ in params}
        if (len(keys) != len(params) or len(params) > 13 or any(t not in KINDS for _, t in params)
                or any(not re.fullmatch(r"[a-zA-Z_][a-zA-Z_0-9]{0,24}", key) for key in keys)):
            raise ValueError(f"review scalar schema for {root}")
        fields += len(keys)
        shapes.add(params)
        if all(t in NUMERIC for _, t in params):
            numeric_count += 1
            numeric_shapes.add(params)
            encoded, digest, data = live(params, {k: str(2**511 - 1) for k in keys})
            if len(params) > 8 or len(data) > 1395:
                raise ValueError(f"review numeric record size for {root}")
            payload = data.hex()
        else:
            encoded, digest = schema(tuple((k, KINDS[t]) for k, t in params))
            payload = "-"
        rows.append(f"{root} {encoded.hex()} {digest.hex()} {payload}\n")
    if ((len(roots), len(rows), fields, len(shapes), numeric_count, len(numeric_shapes))
            != (87, 84, 196, 57, 31, 17) or sha256("".join(rows).encode()).hexdigest() != LAYOUTS):
        raise ValueError("review writer schema and numeric record inventory")


REVIEWED = {
    "schema": "9e13c6af3cf4c69eabcb9849775b4912bb3971c71ce16ebd8ef69122ecab6534",
    "derive": "4b523ba2677fd700f778d443632f7c2f0a1321adefbef1e5f01438e79d837206",
    "canonical": "3cc7fd385f058f18cfa50e03bcd85b78693139b935a5e2d283b5d233e4c1dea7",
    "prefixes": "5daa2621875bba497064c224cbe2051ba2cde3c33414df25434b37c76776b1fa",
    "elements": "b751e522a9f3b07b025d054e5e0480841c77cb60169fa190547461ac7d79b06e",
}


def sources(iroha: Path) -> dict[str, str]:
    extra = {
        "codec": "ivm_abi/src/codec", "derive": "norito_derive/src/lib",
        "indices": "norito_derive_syntax/src/enum_index", "encoder": "norito/src/core/encoder",
        "lib": "norito/src/lib", "call": "iroha_contract_deploy/src/call",
    }
    return numeric.sources(iroha) | {
        key: (iroha / "crates" / f"{file}.rs").read_text(encoding="utf-8") for key, file in extra.items()}


def reviewed(src: dict[str, str]) -> dict[str, str]:
    def functions(key, names):
        return "\n".join(one(src[key], rf"^(?:pub(?:\(\w+\))? )?(?:const )?fn {name}[<(].*?^\}}$")
                         for name in names.split())

    core = src["core"]
    return {
        "schema": "\n".join([
            *(one(src["entry"], rf"^/// {first}[^\n]*\n#\[derive\(.*?^\}}$") for first in (
                "Leaf representation used", "One preorder node in an exact public",
                "Canonical wire atom in a public", "Schema-bound canonical Norito payload supplied",
                "One named field in a public entrypoint", "Compiler-emitted schema for one public")),
            one(src["entry"], r"^/// Flat, compiler-emitted recursive value type schema\..*?^\}$"),
            functions("entry", "is_canonical_kotodama_identifier"),
            functions("call", "entrypoint_arguments"),
        ]),
        "derive": "\n".join([
            # Discriminants and explicit codec indices both decide a wire tag.
            functions("indices", "enum_variant_indices explicit_discriminant codec_index consume_other_option"),
            functions("derive", "u8_array_len enum_variant_bindings serialize_framed_field "
                      "framed_field_len_add derive_struct_len_body struct_fields active_struct_fields "
                      "struct_serialize_calls derive_struct_serialize derive_enum_serialize expand_serialize"),
        ]),
        "canonical": "\n".join([
            functions("codec", "encode_canonical_norito"),
            functions("lib", "encode_canonical encode_canonical_with_prefix"),
            one(core, r"^    pub const COMPACT_LEN: [^\n]+;$"),
            functions("core", "default_encode_flags finalized_encode_flags to_bytes_in_with_prefix"),
            one(core, r"^    fn checksum\(&self\).*?^    \}$"),
            one(core, r"^    pub\(crate\) fn for_layout_code\(.*?^    \}$"),
        ]),
        "prefixes": "\n".join([
            functions("core", "compact_len_enabled_for_flags write_len write_len_with_flags encode_varint "
                      "write_varint_len dense_layout_active effective_layout_flags "
                      "write_len_prefixed write_framed_payload write_measured_child write_enum_tag"),
            functions("encoder", "reserve_prefix"),
            one(src["encoder"], r"^    fn begin_child\(.*?^    \}$"),
            one(core, r"^const MAX_VARINT_BYTES: [^\n]+;$"),
            one(src["encoder"], r"^const FIXED_PREFIX_LEN: [^\n]+;$"),
            one(src["encoder"], r"^    fn patch_prefix\(.*?^    \}$"),
            one(src["encoder"], r"^    fn widen_prefix\(.*?^    \}$"),
            one(src["encoder"], r"^    pub\(super\) fn write_framed_child\(.*?^    \}$"),
        ]),
        "elements": "\n".join([
            functions("core", "write_seq_len write_entry_count write_element_sequence write_byte_slice"),
            one(core, r"^impl EntryCount \{.*?^\}$"),
            one(core, r"^impl SequenceShape \{.*?^\}$"),
            # Pin both the shared serializer and its concrete expansion sites.
            one(core, r"^macro_rules! impl_le_scalar \{.*?^\}$"),
            one(core, r"^impl_le_scalar!\(u32\);$"),
            one(src["encoder"], r"^    pub fn write_array<.*?^    \}$"),
            one(core, r"^macro_rules! impl_text_payload \{.*?^\}$"),
            one(core, r"^impl_text_payload!\(String\);$"),
            *(one(core, rf"^impl SerializePayload for {re.escape(t)} \{{.*?^\}}$")
              for t in ("u8", "&[u8]")),
            # A bool is one checked u8, so pin the wrapper and its conversion.
            one(core, r"^macro_rules! impl_checked_scalar \{.*?^\}$"),
            one(core, r"^impl_checked_scalar!\(bool as u8, .*?^\}\);$"),
            one(core, r"^impl<T: SerializePayload> SerializePayload for Vec<T> \{.*?^\}$"),
        ]),
    }


def check(src: dict[str, str]) -> None:
    # Reuse the schema iteration, scalar frame, header, CRC and marked hash pins.
    numeric.check(src)
    for name, body in reviewed(src).items():
        if sha256(body.encode()).hexdigest() != REVIEWED[name]:
            raise ValueError(f"review argument record source for {name}")


def compare(roots: dict, fixture: tuple, lean: str) -> None:
    inventory(roots)
    if lean != render(roots, fixture):
        raise ValueError("review RecordVectors.lean against the reconstructed records")


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("iroha", type=Path)
    parser.add_argument("--vectors", type=Path, default=DEFAULT, help="formal/SoraSwap directory")
    args = parser.parse_args()
    try:
        check(sources(args.iroha))
        fixture = shared(json.loads((args.iroha / GOLDEN).read_text(encoding="utf-8")))
        roots = signatures((args.vectors / "AssetSignatures.lean").read_text(encoding="utf-8"))
        compare(roots, fixture, (args.vectors / "RecordVectors.lean").read_text(encoding="utf-8"))
    except (OSError, ValueError, KeyError) as exc:
        parser.exit(1, f"{exc}\n")
    print("Checked 87 writer signatures, 84 schemas, 31 numeric records and four Lean vectors.")


if __name__ == "__main__":
    main()
