# SPDX-License-Identifier: Apache-2.0
"""Read the current baseline artifact framing and emit a CodeHeader.Header.

The Lean reader independently decodes the raw header, including each compact
entry descriptor. The Python side additionally checks the CNTR checksum,
literal descriptor extents, pointer hashes and PCs against the code length.
Neither decoder replaces Iroha contract admission.
"""
from hashlib import blake2b
import re
from struct import unpack_from

from check_numeric_frame import crc64


ABI = bytes.fromhex("9efc1799b241b87b11ae2a8670a13ae62ae56fefb47efdb3dd51c1c553963623")
FRAME = bytes.fromhex("4e52543000004278c414197d68d9cbb2dadea740238700")
BASE = 49
LIMIT = 1 << 20


def _fields(data: bytes, count: int) -> list[bytes]:
    """Exact field count and canonical ULEB128 lengths within the image bound."""
    pos = 0
    parts = []
    for _ in range(count):
        size = 0
        for offset in (0, 7, 14):
            if pos >= len(data):
                raise ValueError("truncated CNTR field length")
            byte = data[pos]
            pos += 1
            size |= (byte & 127) << offset
            if byte < 128:
                if offset and not byte:
                    raise ValueError("noncanonical CNTR field length")
                break
        else:
            raise ValueError("oversized CNTR field length")
        if not size or size > len(data) - pos:
            raise ValueError("invalid CNTR field extent")
        parts.append(data[pos:pos + size])
        pos += size
    if pos != len(data):
        raise ValueError("trailing CNTR fields")
    return parts


def _methods(body: bytes) -> list[tuple[str, int]]:
    interface = _fields(body, 14)
    if interface[2] != ABI or interface[3] != bytes(8):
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
    if (not 97 <= len(raw) <= BASE + LIMIT
            or raw[:8] != bytes.fromhex("49564d0001010000")
            or raw[16:49] != b"\x01" + ABI or raw[49:53] != b"CNTR"
            or raw[57:80] != FRAME or raw[96] != 2):
        raise ValueError("expected baseline V1 CNTR metadata")
    end = 57 + int.from_bytes(raw[53:57], "little")
    if end > len(raw) or end != 97 + int.from_bytes(raw[80:88], "little"):
        raise ValueError("inconsistent CNTR lengths")
    body = raw[97:end]
    if crc64(body) != int.from_bytes(raw[88:96], "little"):
        raise ValueError("CNTR checksum mismatch")
    entries = _methods(body)
    offset = _literals(raw, end)
    if (len(raw) - offset) % 4 or any(pc >= len(raw) - offset for _, pc in entries):
        raise ValueError("entrypoint outside the instruction stream")
    return f"⟨{offset},0x{raw[:offset][::-1].hex()}⟩", offset, entries
