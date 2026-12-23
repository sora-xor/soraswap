#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Bind the entry and return of totals_at_tick and the lot computation."""
from hashlib import sha256
from pathlib import Path
from struct import pack, unpack_from

import check_auction_crossing as crossing
from check_auction_reads import loop, blocks, sidecars, iroha_hash, definitions, NAME

MODEL = loop.MODEL.with_name("AuctionEntry.lean")
BLOCKS = {
    "unitWords": (207, 21), "lotWords": (2462, 65), "entryWords": (5851, 74),
    "absentWords": (6152, 8), "restoreWords": (6265, 20),
}
MODEL_SHA256 = "ac7624f5c0a82b969e16e5b9fa2870c88996b862fe923649ba8d9b7072386867"
WORDS = {17: 3, 19: 136, 36: 144, 48: 128, 87: -208, 93: 208}
POINTERS = {
    # Quantity 10^-28 and the indexed first order map.
    13: (0x10, bytes.fromhex("4e5254300000e4769984c81ce0e8b678f2eb06274ee3000600000000000000"
                             "e9c594cbab60b3950001000000011c")),
    65: (3, NAME + bytes.fromhex("1900000000000000aff854635b0bb9bb0218") + b"EpochFirstOrderIndexById"),
}
SPANS = (
    (207, 213, 10139, 10332), (213, 228, 10252, 10326),
    (2462, 2474, 10487, 10862), (2474, 2481, 10607, 10642),
    (2481, 2496, 10651, 10745), (2496, 2508, 10754, 10835),
    (2508, 2514, 10802, 10825), (2514, 2519, 10844, 10856),
    (2519, 2527, 10487, 10862), (5851, 5875, 11677, 13019),
    (5875, 5890, 11777, 11826), (5890, 5924, 11915, 12010),
    (5924, 5925, 11677, 13019), (6152, 6158, 11915, 12010),
    (6158, 6159, 11677, 13019), (6159, 6160, 11915, 12010),
    (6257, 6285, 12938, 13013),
)


def fragments(code: bytes, model: str) -> None:
    if len(code) != 4*loop.LENGTH:
        raise ValueError("wrong auction instruction count")
    used = blocks(code, model, BLOCKS)
    if used != ({(0x34, i) for i in POINTERS.keys() | {1, 14, 39, 63}}
                | {(0x35, i) for i in WORDS.keys() | crossing.reads.WORDS.keys()}):
        raise ValueError("unreviewed entry literal")
    _, start, rest = model.partition("def program")
    if sha256(definitions(start + rest).encode()).hexdigest() != MODEL_SHA256:
        raise ValueError("review changed entry interpreter, arithmetic or frame interface")


def literals(artifact: bytes) -> None:
    crossing.literals(artifact)  # Includes decimal one, typed zero and EpochId.
    for i in WORDS.keys() | POINTERS.keys():
        a, = unpack_from("<Q", artifact, loop.DIRECTORY + 16 + 8*i)
        if i + 1 == loop.COUNT:
            size, = unpack_from("<I", artifact, loop.DIRECTORY + 12)
            b = 16 + 8*loop.COUNT + size
        else:
            b, = unpack_from("<Q", artifact, loop.DIRECTORY + 24 + 8*i)
        start, end = (loop.DIRECTORY + (v % (1 << 56)) for v in (a, b))
        item = artifact[start:end]
        if i in WORDS:
            if a >> 56 != 1 or item != pack("<q", WORDS[i]):
                raise ValueError(f"changed entry word literal {i}")
            continue
        tag, payload = POINTERS[i]
        if a >> 56 != 0 or item != pack(">HBI", tag, 1, len(payload)) + payload + iroha_hash(payload):
            raise ValueError(f"changed entry pointer literal {i}")


def callables(artifact: bytes) -> None:
    # One or three Int inputs, one Quantity result.
    result = b"CS1\0" + pack("<Q", 1) + b"\x05\x02"
    for offset, pc, frame, n in ((5822, 207, 32, 1), (6605, 2462, 80, 3)):
        arg = b"CS1\0" + pack("<Q", n) + b"\x05\x00"*n
        row = pack("<BQBIB", 8, 4*pc, 4, frame, len(arg)) + arg + bytes([len(result)]) + result
        if not artifact.startswith(bytes([len(row)]) + row, offset):
            raise ValueError(f"changed entry helper at word {pc}")


def locations(budget: list[dict], mapping: list[dict], source: bytes) -> None:
    for name, start, end, frame, low, high in (
            ("asset_unit", 207, 228, 32, 10139, 10332),
            ("lot_for_tick", 2462, 2527, 80, 10487, 10862)):
        found = [r for r in budget if r["function_name"] == name]
        if (len(found) != 1 or found[0]["source_path"] != loop.SOURCE
                or tuple(found[0][k] for k in ("pc_start", "pc_end", "frame_bytes", "byte_start", "byte_end"))
                != (start*4, end*4, frame, low, high)):
            raise ValueError(f"changed budget for {name}")
    for start, end, low, high in SPANS:
        rows = [r for r in mapping if r["pc_start"] < end*4 and r["pc_end"] > start*4]
        kind = "function" if low in (10139, 10487, 11677) else "statement"
        name = "asset_unit" if start < 228 else "lot_for_tick" if start < 2527 else "totals_at_tick"
        if (len(rows) != 1 or rows[0]["source_path"] != loop.SOURCE
                or rows[0]["function_name"] != name or rows[0]["source_kind"] != kind
                or tuple(rows[0][k] for k in ("pc_start", "pc_end", "byte_start", "byte_end"))
                != (4*start, 4*end, low, high)):
            raise ValueError(f"changed entry source span at word {start}")
    if sha256(source[10139:10332] + source[10487:10862]).hexdigest() != (
            "bc3f186d8613eb9d452f65fb407fa054e1249046eeb252143a9242c213a20e2e"):
        raise ValueError("changed auction unit or lot source")


def check(path: Path = loop.ARTIFACT) -> None:
    artifact = path.read_bytes()
    crossing.check(path)  # Includes tick_price, shared literals and totals_at_tick source.
    fragments(artifact[loop.START:], MODEL.read_text())
    literals(artifact)
    callables(artifact)
    locations(*sidecars(path, artifact), loop.RETAINED.read_bytes())


if __name__ == "__main__":
    check()
    print("Checked 188 additional auction entry, lot and register restoration words")
