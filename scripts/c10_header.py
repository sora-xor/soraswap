# SPDX-License-Identifier: Apache-2.0
"""Read C10 ABI-v1 production contracts with a CNTR and a literal table.

The Python pass checks pointer digests and bounds the complete executable.
CodeC10Header independently checks the fixed header, CNTR checksum, public
directory, literal extents and code boundary. Neither pass performs full
Norito admission, permission validation or instruction verification.
"""
from hashlib import blake2b, sha256
from pathlib import Path
import re
from struct import unpack_from

from check_numeric_frame import crc64
from code_header import _fields  # Generic canonical compact field lengths.


ABI = bytes.fromhex("53704f53d8ca5eef21077f3f678b89dcd3d248a7ad25eb5e33514743dcd72ca5")
FRAME = bytes.fromhex("4e52543000004278c414197d68d9cbb2dadea740238700")
BASE = 48
LIMIT = 1 << 20

# Hash the format and its readers separately from VM execution. Missing or
# multiply defined fragments fail the check before any image is interpreted.
HEADER_REVIEW = {
    "golden": "b998042ba3145e0859c11d55d5d5383ff91ac9d4a93985293e1007bdad469254",
    "layout": "d7c3bf3847587761bf53bf048439f8750f07378ce6368d8bf5678b45a5e1fca1",
    "profile": "282f97495f0f541046b59824a1babd72e97722720495ba0b9283c6b8c0fb3230",
    "interface": "b601bc9163d3ff0b63271995f9b9bf548d84fc92a21aadce36709c017cec4354",
    "sections": "4ca2d69616686b32d4a7bab547ebd9b8522e426073db31c5333b963fa1d0cf4c",
    "norito": "96b0b4d3e1b4da25134695f13be9a1978520175251c3aaf14dcee61c1da91d10",
    "descriptors": "b30c2cde4bdc786588c9fdc7fb9e32a52075bf8bdd2fa74146745f7416b3fefc",
    "literals": "6e95ebdaafde2c98e06a95e6c06b44dfe80b30cd3f2372043f4e8f6a43058c98",
    "pointer": "06c09a0c9233dc419c2f3e17e518c052f30e0c1b9ee4fd7bc460789924106dfd",
    "encoding": "08960172289308e59c0ab387ffa709a397babea215829313fa4a5cccff5ac5ac",
    "emission": "21b9dc5f3976228c1e7332a5b4f8a210dbab8dbe63089dc46a4450226fa56e2a",
}


def _one(text: str, pattern: str) -> str:
    rows = list(re.finditer(pattern, text, re.M | re.S))
    if len(rows) != 1:
        raise ValueError(f"expected one Rust header fragment matching {pattern}")
    return rows[0].group()


def fragments(root: Path) -> dict[str, str]:
    crates = root / "crates"
    source = crates / "ivm_abi/src"
    metadata = (source / "metadata.rs").read_text()
    literals = (source / "metadata/literal_table.rs").read_text()
    compiler = (crates / "kotodama_lang/src/compiler.rs").read_text()
    fixture = (crates / "iroha_data_model/tests/fixtures/abi_v1_hash.rs").read_text()
    constants = ("MAGIC", "HEADER_SIZE", "HEADER_BUDGET_OFFSET", "HEADER_ABI_VERSION_OFFSET",
                 "HEADER_ABI_HASH_OFFSET", "MAX_PROGRAM_IMAGE_BYTES_V1", "LITERAL_SECTION_MAGIC",
                 "LITERAL_KIND_SHIFT", "LITERAL_OFFSET_MASK", "CONTRACT_INTERFACE_SECTION_MAGIC",
                 "CONTRACT_INTERFACE_SECTION_HEADER_SIZE", "CONTRACT_INTERFACE_SCHEMA_NAME_V1",
                 "CONTRACT_FEATURE_BIT_ZK")
    return {
        "golden": _one(fixture, r'^pub const ABI_V1_HASH_GOLDEN: &str =\s*"[0-9a-f]{64}";$'),
        "layout": "\n".join([*(_one(metadata, rf"^(?:pub )?const {name}: [^\n]+;$")
                                for name in constants), _one(metadata, r"^pub mod mode \{.*?^\}")]),
        "profile": _one((source / "metadata/program_header.rs").read_text(),
                        r"^pub\(super\) fn parse\(.*?^\}"),
        "interface": "\n".join(_one(metadata, rf"^pub struct {name} \{{.*?^\}}") for name in
                               ("EmbeddedEntrypointDescriptor", "EmbeddedContractInterfaceV1")),
        "sections": "\n".join(_one(metadata, rf"^fn {name}\(.*?^\}}") for name in
                              ("parse_program_sections", "parse_contract_interface_section",
                               "parse_literal_section")),
        "norito": _one((source / "metadata/section_decode.rs").read_text(),
                       r"^pub\(super\) fn decode<T>\(.*?^\}"),
        "descriptors": "\n".join([
            _one(metadata, r"^pub enum LiteralKindV1 \{.*?^impl TryFrom<u8> for LiteralKindV1 \{.*?^\}"),
            _one(metadata, r"^pub const fn encode_literal_descriptor\(.*?^\}"),
            _one(metadata, r"^pub fn decode_literal_descriptor\(.*?^\}"),
        ]),
        "literals": "\n".join(_one(literals, rf"^    (?:pub )?fn {name}\(.*?^    \}}") for name in
                              ("validate", "descriptor", "raw_entry")),
        "pointer": _one((source / "pointer_abi.rs").read_text(),
                        r"^pub fn validate_tlv_bytes\(.*?^\}"),
        "encoding": "\n".join(_one(metadata, rf"^    pub fn {name}\(.*?^    \}}") for name in
                              ("encode_for_policy", "encode_section_with_prefix")),
        "emission": "\n".join([
            _one(compiler, r"^        let \(mode, max_cycles\) = if .*?^        let meta = ProgramMetadata \{.*?^        \};"),
            _one(compiler, r"^        let feature_bits = if meta.mode .*?^        out.extend_from_slice\(&code\);"),
        ]),
    }


def review(root: Path) -> None:
    source = fragments(root)
    actual = {k: sha256(v.encode()).hexdigest() for k, v in source.items()}
    changed = {k for k in actual.keys() | HEADER_REVIEW.keys() if actual.get(k) != HEADER_REVIEW.get(k)}
    if f'"{ABI.hex()}"' not in source["golden"]:
        changed.add("ABI")
    if changed:
        raise ValueError(f"review Iroha C10 header: {', '.join(sorted(changed))}")


def _methods(body: bytes, mode: int) -> list[tuple[str, int]]:
    interface = _fields(body, 14)
    if interface[2] != ABI or interface[3] != mode.to_bytes(8, "little"):
        raise ValueError("embedded CNTR ABI or feature mismatch")
    methods = interface[8]
    count = int.from_bytes(methods[:8], "little")
    if not 0 < count <= len(methods) - 8:
        raise ValueError("invalid entrypoint count")
    names = set()
    positions = set()
    entries = []
    for row in _fields(methods[8:], count):
        fields = _fields(row, 13)
        name, = _fields(fields[0], 1)
        if not re.fullmatch(rb"[a-zA-Z_][a-zA-Z_0-9]*", name):
            raise ValueError("non-identifier entrypoint name")
        pc = int.from_bytes(fields[12], "little")
        if len(fields[12]) != 8 or pc % 4:
            raise ValueError("invalid byte PC")
        if name in names or pc in positions:
            raise ValueError("duplicate entrypoint name or PC")
        names.add(name)
        positions.add(pc)
        entries.append((name.decode("ascii"), pc))
    return entries


def _literals(raw: bytes, start: int) -> int:
    if start + 16 > len(raw) or raw[start:start + 4] != b"LTLB":
        raise ValueError("missing literal directory")
    count, pad, length = unpack_from("<III", raw, start + 4)
    first = start + 16 + count * 8
    end = first + length
    if (not 0 < count <= 65536 or pad != (BASE - end) % 4 or
            end + pad > len(raw) or any(raw[end:end + pad])):
        raise ValueError("invalid LTLB extent or padding")
    entries = [divmod(word, 1 << 56) for word in unpack_from(f"<{count}Q", raw, start + 16)]
    offsets = [start + pos for _, pos in entries] + [end]
    if offsets[0] != first or any(a >= b for a, b in zip(offsets, offsets[1:])):
        raise ValueError("invalid literal boundaries")
    for i, (kind, _) in enumerate(entries):
        item = raw[offsets[i]:offsets[i + 1]]
        if kind == 1 and len(item) == 8:
            continue
        if kind != 0 or len(item) < 39 or item[2] != 1 or int.from_bytes(item[3:7], "big") != len(item) - 39:
            raise ValueError("invalid literal type or width")
        digest = bytearray(blake2b(item[7:-32], digest_size=32).digest())
        digest[-1] |= 1
        if digest != item[-32:]:
            raise ValueError("literal pointer checksum mismatch")
    return end + pad


def parse(raw: bytes) -> tuple[str, int, list[tuple[str, int]]]:
    """Return the Lean literal, absolute code offset and relative byte PCs."""
    if (not 96 <= len(raw) <= BASE + LIMIT
            or raw[:6] != b"IVM\x00\x01\x01" or raw[15:48] != b"\x01" + ABI
            or raw[48:52] != b"CNTR" or raw[56:79] != FRAME or raw[95] != 2):
        raise ValueError("expected C10 ABI-v1 CNTR metadata")
    mode = raw[6]
    cycles = int.from_bytes(raw[7:15], "little")
    if mode not in (0, 1) or bool(mode) != bool(cycles):
        raise ValueError("invalid C10 mode or cycle bound")
    end = 56 + int.from_bytes(raw[52:56], "little")
    if end > len(raw) or end != 96 + int.from_bytes(raw[79:87], "little"):
        raise ValueError("inconsistent CNTR lengths")
    body = raw[96:end]
    if crc64(body) != int.from_bytes(raw[87:95], "little"):
        raise ValueError("CNTR checksum mismatch")
    entries = _methods(body, mode)
    offset = _literals(raw, end)
    if (len(raw) - offset) % 4 or any(pc >= len(raw) - offset for _, pc in entries):
        raise ValueError("entrypoint outside the instruction stream")
    return f"⟨{offset},0x{raw[:offset][::-1].hex()}⟩", offset, entries
