#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Bind the live auction row continuation to the local baseline image."""
from hashlib import sha256
from pathlib import Path
from struct import pack, unpack_from

import check_auction_reads as reads
from check_auction_reads import loop, blocks, sidecars, iroha_hash, definitions, NAME
from check_fill_posting import QUANTITY_SCHEMA, ZERO_QUANTITY

MODEL = reads.MODEL.with_name("AuctionCrossing.lean")
BLOCKS = {
    "capacityWords": (692, 91), "amountWords": (2693, 57), "crossWords": (2750, 145),
    "priceWords": (5827, 24), "sideWords": (6066, 51), "guardWords": (6204, 29),
    "wholeWords": (6288, 54),
}
MODEL_SHA256 = "cd1a39721eece9ed281ab70493688b6bd4f6773e4f82330800ed1c3035cf03f6"
WORDS = {40: 2, 47: 5}
INT = bytes.fromhex("4e525430000007c039457363b9e1d36bbd31d93dec4a000500000000000000")
DECIMAL = bytes.fromhex("4e5254300000ba2ffed52e4d8ee16f17efefe182852400")
POINTERS = {
    12: (0x11, INT + bytes.fromhex("7744258c0a40236600010000001c")),  # 28
    14: (0x12, DECIMAL + bytes.fromhex("0600000000000000f541369a1e85596400010000000100")),  # 1
    23: (3, NAME + bytes.fromhex("0a000000000000007b54ec32d20f57f80209") + b"OrderSide"),
    24: (0x11, INT + bytes.fromhex("3060c775e8934d63000100000002")),  # 2
    30: QUANTITY_SCHEMA,
    39: ZERO_QUANTITY,
    71: (3, NAME + bytes.fromhex("0c00000000000000cf470f9de03b4928020b") + b"OrderAmount"),
    72: (3, NAME + bytes.fromhex("0f00000000000000bfe56380f7bea11d020e") + b"OrderLimitTick"),
    86: (0x12, DECIMAL + bytes.fromhex("08000000000000002124914db2af96ca000300000040420f00")),  # 10^6
}
# Callable record offset, function start, frame, input leaf types, result
# leaf, function name and source range. Int=0, Decimal=1, Quantity=2, Name=6.
HELPERS = (
    (5963, 692, 96, (6, 0, 0, 0, 2), 2, "capacity_for_order", 11306, 11671),
    (6789, 2693, 48, (6,), 2, "order_amount_value", 5183, 5308),
    (6834, 2750, 64, (6, 0), 0, "order_crosses_tick", 9742, 10133),
    (7270, 5827, 32, (0,), 1, "tick_price", 8632, 8768),
    (7373, 6288, 48, (2, 2), 2, "whole_lots", 10868, 11300),
)


def fragments(code: bytes, model: str) -> None:
    if len(code) != 4*loop.LENGTH:
        raise ValueError("wrong auction image size")
    used = blocks(code, model, BLOCKS)
    if used != ({(0x34, i) for i in POINTERS.keys() | {1, 2, 6, 7}}
                | {(0x35, i) for i in WORDS.keys() | reads.WORDS.keys()}):
        raise ValueError("unreviewed auction crossing literal")
    _, start, rest = model.partition("def program")
    if sha256(definitions(start + rest).encode()).hexdigest() != MODEL_SHA256:
        raise ValueError("review changed crossing interpreter, case partition or arithmetic")


def literals(artifact: bytes) -> None:
    reads.literals(artifact)
    for i in WORDS.keys() | POINTERS.keys():
        a, b = unpack_from("<QQ", artifact, loop.DIRECTORY + 16 + 8*i)
        start, end = (loop.DIRECTORY + (v % (1 << 56)) for v in (a, b))
        item = artifact[start:end]
        if i in WORDS:
            if a >> 56 != 1 or item != pack("<q", WORDS[i]):
                raise ValueError(f"changed auction crossing word literal {i}")
            continue
        tag, payload = POINTERS[i]
        if a >> 56 != 0 or item != pack(">HBI", tag, 1, len(payload)) + payload + iroha_hash(payload):
            raise ValueError(f"changed auction crossing pointer literal {i}")


def callables(artifact: bytes) -> None:
    def schema(leaves):
        return b"CS1\0" + pack("<Q", len(leaves)) + b"".join(bytes((5, t)) for t in leaves)
    for offset, pc, frame, args, out, *_ in HELPERS:
        arg, result = schema(args), schema((out,))
        row = pack("<BQBIB", 8, 4*pc, 4, frame, len(arg)) + arg + bytes([len(result)]) + result
        if not artifact.startswith(bytes([len(row)]) + row, offset):
            raise ValueError(f"changed auction crossing callable at word {pc}")


def locations(budget: list[dict], mapping: list[dict], source: bytes) -> None:
    sizes = dict(BLOCKS.values())
    chunks = []
    for _, pc, frame, _, _, name, lo, hi in HELPERS:
        rows = [r for r in budget if r["function_name"] == name]
        if (len(rows) != 1 or rows[0]["source_path"] != loop.SOURCE
                or tuple(rows[0][k] for k in ("pc_start", "pc_end", "frame_bytes", "byte_start", "byte_end"))
                != (pc*4, (pc+sizes[pc])*4, frame, lo, hi)):
            raise ValueError(f"changed {name} budget")
        chunks.append(source[lo:hi])
    chunks.append(source[9006:9301])  # inlined base_capacity_for_bid
    if sha256(b"".join(chunks)).hexdigest() != "0c494ba3dd0be6c1376c40fe91107190ed4f3161444105ffff5ba31cc69ee5a6":
        raise ValueError("changed auction crossing or arithmetic helpers")

    # Bind all 82 ranges, including the inlined bid capacity and the caller.
    spans = []
    for start, count in BLOCKS.values():
        for r in mapping:
            if r["pc_start"] < 4*(start+count) and r["pc_end"] > 4*start:
                if r["source_path"] != loop.SOURCE:
                    raise ValueError("changed auction crossing source path")
                spans.append(tuple(r[k] for k in ("pc_start", "pc_end", "function_name",
                                                  "source_kind", "byte_start", "byte_end")))
    if sha256(repr(sorted(spans)).encode()).hexdigest() != "843f0d32705def604f18a2e3190bd562eaa0f8214721f574d518b69b9d321f8e":
        raise ValueError("changed auction crossing source locations")


def check(path: Path = loop.ARTIFACT) -> None:
    artifact = path.read_bytes()
    reads.check(path)  # Includes the shared branch at 6064 and the totals_at_tick source.
    fragments(artifact[loop.START:], MODEL.read_text())
    literals(artifact)
    callables(artifact)
    locations(*sidecars(path, artifact), loop.RETAINED.read_bytes())


if __name__ == "__main__":
    check()
    print("Checked 451 additional auction crossing and capacity words and five callables")
