#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Check canonical identifier frames and complete mixed writer examples.

Only public test inputs are used. The source comparisons and synthetic vectors
do not establish native admission, ICU equivalence or execution by a VM.
"""
import argparse
from collections import Counter
from functools import lru_cache
from hashlib import blake2b, sha256
import json
from pathlib import Path
from re import escape

from check_argument_digest import digest as blake3
import check_argument_record as records
import check_argument_source

# Cache by the complete source and pattern for in-memory mutation tests.
one = lru_cache(maxsize=512)(check_argument_source.one)

DEFAULT = Path(__file__).resolve().parents[1] / "formal" / "SoraSwap"
BASE58 = "123456789ABCDEFGHJKLMNPQRSTUVWXYZabcdefghijkmnopqrstuvwxyz"
I105 = BASE58 + "ｲﾛﾊﾆﾎﾍﾄﾁﾘﾇﾙｦﾜｶﾖﾀﾚｿﾂﾈﾅﾗﾑｳヰﾉｵｸﾔﾏｹﾌｺｴﾃｱｻｷﾕﾒﾐｼヱﾋﾓｾｽ"
TYPES = {
    "name": (3, "name::model::Name"),
    "domain": (8, "domain::model::DomainId"),
    "asset": (2, "asset::id::model::AssetDefinitionId"),
    "account": (1, "account::model::AccountId"),
}


def digits(n: int, alphabet: str) -> str:
    chars = []
    while n:
        n, i = divmod(n, len(alphabet))
        chars.append(alphabet[i])
    return "".join(reversed(chars))


def asset(uuid: bytes) -> tuple[str, bytes]:
    if len(uuid) != 16 or uuid[6] >> 4 != 4 or uuid[8] >> 6 != 2:
        raise ValueError("expected a UUIDv4 sample")
    payload = b"\1" + uuid
    address = payload + bytes.fromhex(blake3(payload))[:4]
    return digits(int.from_bytes(address, "big"), BASE58), b"".join(bytes([1, x]) for x in uuid)


def checksum(data: bytes) -> str:
    hrp = b"snx"
    groups = [x >> 5 for x in hrp] + [0] + [x & 31 for x in hrp]
    value = int.from_bytes(data, "big")
    groups.extend((value >> i) & 31 for i in range(395, -1, -5))
    generators = (0x3B6A57B2, 0x26508E6D, 0x1EA119FA, 0x3D4233DD, 0x2A1462B3)
    result = 1
    for digit in [*groups, 0, 0, 0, 0, 0, 0]:
        top = result >> 25
        result = ((result & 0x01FFFFFF) << 5) ^ digit
        for bit, poly in enumerate(generators):
            if top & (1 << bit):
                result ^= poly
    result ^= 0x2BC830A3
    return "".join(I105[(result >> i) & 31] for i in range(25, -1, -5))


# RFC 8032 test 1 public key, also used by EdVectors.public1.
PUBLIC = bytes.fromhex("d75a980182b10ab7d54bfed3c964073a0ee172f3daa62325af021a68f707511a")


def account(chain: int) -> tuple[str, bytes]:
    ident = b"\4\1" + blake2b(b"\4\0\1\x20" + PUBLIC, digest_size=48, person=b"iroha:acct:id:v1").digest()
    prefix = {369: "test", 753: "sora"}[chain]
    body = digits(int.from_bytes(ident, "big"), I105).rjust(59, I105[0])
    return prefix + body + checksum(ident), len(ident).to_bytes(8, "little") + ident


def name(text: str) -> tuple[str, bytes]:
    return text, records.part(text.encode())


def domain(label: str, space: str) -> tuple[str, bytes]:
    body = b"".join(records.part(name(s)[1]) for s in (label, space))
    return label + "." + space, body


def encode(kind: str, body: bytes) -> tuple[bytes, bytes, bytes]:
    tag, typename = TYPES[kind]
    identity = sha256(b"norito:v1:type-name\0iroha_data_model::" + typename.encode()).digest()[:16]
    # Counted raw bytes use no compact lengths. The other three emit them.
    flags = 0 if kind == "account" else 2
    frame = (b"NRT0\0\0" + identity + b"\0" + len(body).to_bytes(8, "little") +
             records.crc64(body).to_bytes(8, "little") + bytes([flags]) + body)
    envelope = tag.to_bytes(2, "big") + b"\1" + len(frame).to_bytes(4, "big") + frame + records.marked(frame)
    return body, frame, envelope


BASE = bytes.fromhex("00112233445546778899aabbccddeeff")
SECOND = bytes.fromhex("0102030405064708890a0b0c0d0e0f10")
EXAMPLES = (
    ("multibyte", "name", 369, name("Café")),
    ("maxName", "name", 369, name("x" * 255)),
    ("qualified", "domain", 369, domain("soraswap", "universal")),
    ("definition", "asset", 369, asset(BASE)),
    ("testnet", "account", 369, account(369)),
    ("mainnet", "account", 753, account(753)),
)
MIXED = (
    ("fees", "n3x.n3x_hub.claim_fees"),
    ("swap", "dlmm.dlmm_pool.swap_exact_in"),
    ("escrow", "escrow.conditional_escrow.open_escrow"),
    ("sale", "launchpad.sale_factory.create_token_sale"),
)


def row(params: tuple, maximum: bool = False) -> tuple[list, bytes]:
    if not any(kind in TYPES for _, kind in params):
        raise ValueError("expected an identifier in this writer")
    entries, atoms = [], []
    for key, kind in params:
        if kind in records.NUMERIC:
            if maximum:
                text = str(2**511 - 1)
            else:
                text = {"quantity": "1", "decimal": "1.25", "integer": "7"}[kind]
            atoms.append(records.number(kind, text))
        else:
            if kind == "asset":
                text, body = asset(SECOND if key in ("output_asset", "payment_asset") else BASE)
            elif kind == "account":
                text, body = account(369)
            elif kind == "name":
                text, body = name("x" * 255 if maximum else "sample")
            elif kind == "domain":
                text, body = domain("a" * 63, "b" * 63) if maximum else domain("soraswap", "universal")
            else:
                raise ValueError("unknown writer parameter")
            atoms.append(records.pointer(encode(kind, body)[2]))
        entries.append((key, text))
    record = records.record(tuple((k, records.KINDS[t]) for k, t in params), atoms)[2]
    return entries, record


def header(module: str, method: str) -> list[str]:
    return ["/- SPDX-License-Identifier: Apache-2.0 -/", f"import SoraSwap.{module}Samples", "",
            f"namespace SoraSwap.{module}Vectors", "", f"open {module}Samples ({method})", "",
            "set_option maxRecDepth 16384", "set_option maxHeartbeats 5000000",
            "set_option exponentiation.threshold 512", ""]


def theorem(lines: list[str], case: str, expression: str, data: tuple) -> None:
    lines.append(f"theorem {case} : {expression}")
    lines.extend("    [" + ",".join(map(str, bs)) + "]" for bs in data)
    lines[-1] += " = true := by decide +kernel"
    lines.append("")


def identifiers() -> str:
    lines = header("Identifier", "sample")
    for case, kind, chain, (text, raw) in EXAMPLES:
        theorem(lines, case, f'sample .{kind} {chain} "{text}"', encode(kind, raw))
    return "\n".join([*lines, "end SoraSwap.IdentifierVectors", ""])


def mixed(roots: dict) -> str:
    lines = header("Mixed", "live")
    for case, root in MIXED:
        entries, raw = row(roots[root])
        args = ",".join(f'("{k}","{v}")' for k, v in reversed(entries))
        theorem(lines, case, f'live 369 "{root}" [{args}]', (raw,))
    return "\n".join([*lines, "end SoraSwap.MixedVectors", ""])




GOLDEN = "fixtures/account/id_commitment_vectors.json"
# SHA-256 over the same rows produced independently by Norito derive on
# equivalent scalar types, with the exact wire names, serializers and inputs.
LAYOUTS = "70b1c4d282ed45657345ea890614989c5fd2a01d409a7d838674ed611cd5fb78"


def inventory(roots: dict) -> None:
    counts, rows = Counter(), []
    for root, params in roots.items():
        if not any(t in TYPES for _, t in params):
            continue
        counts.update(t for _, t in params if t in TYPES)
        _, raw = row(params, maximum=True)
        schema, digest = records.schema(tuple((k, records.KINDS[t]) for k, t in params))
        rows.append(f"{root} {schema.hex()} {digest.hex()} {raw.hex()}\n")
    if (len(rows) != 53 or counts != {"name": 55, "account": 7, "asset": 7, "domain": 1}
            or sha256("".join(rows).encode()).hexdigest() != LAYOUTS):
        raise ValueError("review mixed argument record inventory")


def verify_accounts(fixture: dict) -> None:
    cases = [x for x in fixture["positive"] if x["name"] == "single-ed25519"]
    if len(cases) != 1:
        raise ValueError("review single-ed25519 fixture")
    sample = cases[0]
    test, raw = account(369)
    sora, other = account(753)
    if (sample["controller"]["public_key_hex"] != PUBLIC.hex()
            or raw != other or sample["id_hex"] != raw[8:].hex()
            or sample["i105"]["test"] != test or sample["i105"]["sora"] != sora):
        raise ValueError("review I105 identity fixture")


def sources(iroha: Path) -> dict[str, str]:
    extra = {
        "identity": "norito_derive/src/schema_identity",
        "byte_sequence": "norito/src/core/byte_sequence",
        "name": "iroha_model_base/src/name", "domain": "iroha_model_base/src/domain",
        "account": "iroha_data_model/src/account", "commitment": "iroha_data_model/src/account/commitment",
        "asset": "iroha_data_model/src/asset/id", "base58": "iroha_data_model/src/base58",
    }
    return records.sources(iroha) | {"lock": (iroha / "Cargo.lock").read_text(encoding="utf-8")} | {
        key: (iroha / "crates" / f"{file}.rs").read_text(encoding="utf-8") for key, file in extra.items()}


def reviewed(src: dict[str, str]) -> dict[str, str]:
    def functions(key, names, pad=""):
        return "\n".join(one(src[key], rf"^{pad}(?:pub(?:\(\w+\))? )?(?:const )?fn {name}[<(].*?^{pad}\}}$")
                         for name in names.split())

    def blocks(key, declarations):
        return "\n".join(one(src[key], rf"^impl {escape(decl)} \{{.*?^\}}$") for decl in declarations)

    return {
        # Scope the external Unicode decisions to the reviewed dependencies.
        "profile": "\n".join([
            *(one(src["lock"], rf'^\[\[package\]\]\nname = "{package}"\nversion = [^\n]+\n'
                               r'source = [^\n]+\nchecksum = [^\n]+$') for package in
              ("icu_normalizer", "icu_normalizer_data", "icu_properties", "icu_properties_data",
               "idna", "idna_adapter")),
            one(src["name"], r"^use icu_normalizer::.*?^use idna::\{.*?^\};$"),
        ]),
        "name": "\n".join([
            one(src["name"], r"^pub const MAX_NAME_BYTES: [^\n]+;$"),
            one(src["name"], r"^const EXPECTED_NFC_DATA_SHA256: .*?^\];$"),
            functions("name", "hash_nfc_data_field nfc_data_sha256 checked_nfc_normalizer nfc_normalizer "
                      "is_bidi_control"),
            functions("name", "validate_str normalize validate_canonical require_exact_nfc parse", "    "),
            one(src["name"], r"^    #\[norito_schema\(name = .*?\n    pub struct Name\([^\n]+;$"),
            blocks("name", ("core::fmt::Display for Name", "FromStr for Name", "AsRef<str> for Name",
                            "norito::core::SerializePayload for Name")),
        ]),
        "domain": "\n".join([
            functions("name", "canonicalize_domain_label reject_disallowed_unicode"),
            one(src["domain"], r"^    #\[derive\(.*?^    pub struct DomainId \{.*?^    \}$"),
            functions("domain", "parse_label from_canonical_parts try_new parse_fully_qualified", "    "),
            blocks("domain", ("core::fmt::Display for DomainId",)),
        ]),
        "asset": "\n".join([
            one(src["base58"], r"^const ALPHABET: .*?^pub\(crate\) fn decode_into\(.*?^\}$"),
            one(src["asset"], r"^const ASSET_DEFINITION_ADDRESS_VERSION: .*?"
                              r"^const ASSET_DEFINITION_ADDRESS_TEXT_MAX_LEN: .*?;$"),
            one(src["asset"], r"^    #\[norito_schema\(name = [^\n]+\n    pub struct AssetDefinitionId \{.*?^    \}$"),
            functions("asset", "is_uuid_v4_bytes address_checksum"),
            functions("asset", "from_uuid_bytes canonical_address parse_address_literal address_payload", "    "),
            blocks("asset", ("fmt::Display for AssetDefinitionId", "SerializePayload for AssetDefinitionId")),
        ]),
        # check_i105.py separately follows the I105 parser and chain selection.
        "account": "\n".join([
            one(src["account"], r"^    #\[norito_schema\(name = [^\n]+\n    pub struct AccountId \{.*?^    \}$"),
            functions("account", "from_id_bytes parse_encoded canonical_i105 to_i105_for_discriminant", "    "),
            functions("commitment", "to_i105 from_i105_for_discriminant", "    "),
            blocks("commitment", ("AsRef<[u8]> for AccountIdBytes",)),
            blocks("account", ("fmt::Display for AccountId", "norito::SerializePayload for AccountId")),
        ]),
        "identity": "\n".join([
            functions("derive", "derive_norito_schema finish"),
            functions("identity", "reject_nested expand"),
            one(src["schema"], r"^pub trait NoritoSchema \{.*?^\}$"),
            one(src["schema"], r"^mod frame_hash_memo \{.*?^\}$"),
        ]),
        # A fresh pass must start with no compact length recorded. The
        # account's counted slice leaves it clear even under a compact layout.
        "flags": "\n".join([
            blocks("core", ("DecodeFlagsGuard", "Drop for DecodeFlagsGuard",
                            "EncodeContextGuard", "Drop for EncodeContextGuard")),
            functions("core", "select_flags effective_flags note_compact_len", "    "),
            functions("core", "sanitize_layout_code validate_layout_code current_decode_flags_effective "
                      "note_compact_len_emitted compact_len_used"),
        ]),
        # Names use borrowed text. Minor-0 asset UUIDs are uncounted
        # arrays of framed bytes, while accounts are counted raw slices.
        # records.check covers the text macro and the shared write_byte_slice
        # / SequenceShape dispatch, including the account's &[u8] serializer.
        "elements": "\n".join([
            one(src["args"], r"^use crate::\{.*?^use std::str::FromStr;$"),
            one(src["core"], r"^impl_text_payload!\(&str\);$"),
            one(src["core"], r"^const BYTE_ELEMENT_RUN: [^\n]+;$"),
            one(src["core"], r"^const FIXED_BYTE_STRIDE: [^\n]+;$"),
            blocks("core", ("ByteElementFramer",)),
            one(src["core"], r"^impl<T: SerializePayload, const N: usize> SerializePayload for \[T; N\] \{.*?^\}$"),
            functions("core", "effective_layout_flags is_dense_layout_code dense_layout_active "
                      "flush_byte_run write_framed_byte_run frame_byte_run write_byte_block "
                      "sequence_encoded_len exact_or_hint len_prefixed_payload_len "
                      "len_prefixed_payload_len_with_flags len_prefix_len_with_flags "
                      "seq_len_prefix_len_with_flags varint_encoded_len"),
            one(src["byte_sequence"], r"^pub\(super\) const LENGTH_ONE: [^\n]+;$"),
            functions("byte_sequence", "byte_element_stride"),
        ]),
    }


REVIEWED = {
    "profile": "0ee187c3b20e5c4ec848c10e4793f7ec3f4671a7bf3cfefcd7f8e0d8722fd51c",
    "identity": "227e779b985142d8f9378fd75641834c4f42d6366dc7529894b48f78fe6abba9",
    "flags": "8e9efaebaeb83fbb2734affd1942ed81e701871799ba6ee70f8e4c99a577e869",
    "name": "3bd0fbff4ae69e07b85c29280514dbc40008c07ed4534eebe35459185f0f7861",
    "domain": "939ee9bb00b69bc443e61e8cab7eeb625f033d1aa4ee93cb9ad227e981ad7612",
    "asset": "067f68a06a8ca8327f596c759f2f74120d7b50568df5158080953a4ef9f9a214",
    "account": "f0ec51192d8354812239cdd457e9aa54091ae6719f5e830c1a78682c23999734",
    "elements": "ad723326984344b5f2c311422e9d39af3d093c5caad1ba1feffa3920b26ac925",
}


def check(src: dict[str, str]) -> None:
    for key, source in reviewed(src).items():
        if sha256(source.encode()).hexdigest() != REVIEWED[key]:
            raise ValueError(f"review identifier source for {key}")
    # Includes admissibility checks at encode_leaf_atom, schema iteration,
    # pointer tags, compact flags, frame header, CRC and marked hashes.
    records.check(src)


def compare(roots: dict, leaves: str, records_text: str) -> None:
    if identifiers() != leaves:
        raise ValueError("review IdentifierVectors.lean against the reconstructed identifiers")
    if mixed(roots) != records_text:
        raise ValueError("review MixedVectors.lean against the reconstructed records")


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("iroha", type=Path)
    parser.add_argument("--vectors", type=Path, default=DEFAULT, help="formal/SoraSwap directory")
    args = parser.parse_args()
    try:
        check(sources(args.iroha))
        verify_accounts(json.loads((args.iroha / GOLDEN).read_text(encoding="utf-8")))
        roots = records.signatures((args.vectors / "AssetSignatures.lean").read_text(encoding="utf-8"))
        inventory(roots)
        compare(roots, (args.vectors / "IdentifierVectors.lean").read_text(encoding="utf-8"),
                (args.vectors / "MixedVectors.lean").read_text(encoding="utf-8"))
    except (OSError, ValueError, KeyError) as exc:
        parser.exit(1, f"{exc}\n")
    print("Checked four identifier codecs, 53 mixed argument records and ten Lean vectors.")


if __name__ == "__main__":
    main()
