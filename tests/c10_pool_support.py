# SPDX-License-Identifier: Apache-2.0
"""C10 DLMM test images with explicit code placement and fresh literal offsets."""
from pathlib import Path
import re
from struct import pack

from test_c10_header import c10


def block(module, name):
    path = Path(__file__).resolve().parents[1] / "formal" / "SoraSwap" / f"{module}.lean"
    source = path.read_text()
    if name == "back":
        token, = re.findall(r"^def back : Nat := (0x[0-9a-f]{8})$", source, re.M)
        return [int(token, 16)]
    raw, = re.findall(rf"^def {name} : List Nat :=\s*\[([^\]]+)\]$", source, re.M)
    return [int(word, 16) for word in raw.split(",")]


def pool_image(header, items, words):
    directory = payload = b""
    for item in items:
        start = 16 + 8 * len(items) + len(payload)
        directory += pack("<Q", start | (isinstance(item, int) << 56))
        payload += pack("<Q", item) if isinstance(item, int) else item
    pad = (-len(header) - len(payload)) % 4
    raw = header + b"LTLB" + pack("<III", len(items), pad, len(payload)) + directory + payload + bytes(pad)
    raw += b"".join(pack("<I", w) for w in words or [0])
    _, offset, _ = c10.parse(raw)
    return f'⟨"dlmm.dlmm_pool",{len(raw)},0x{raw[::-1].hex()},{offset}⟩'
