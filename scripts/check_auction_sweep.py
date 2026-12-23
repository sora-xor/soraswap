#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Bind the outer auction sweep, ranking and distance calculation to the local image."""
from hashlib import sha256
from pathlib import Path
from struct import pack, unpack_from

import check_auction_loop as loop
from check_auction_totals import definitions
from check_fill_posting import STATE_PATH, blocks, iroha_hash, sidecars

MODEL = loop.MODEL.with_name("AuctionSweep.lean")
BLOCKS = {"entryCode": (1059, 62), "bodyCode": (1138, 186),
          "capCode": (1445, 25), "distanceCode": (3611, 38)}
WORDS = {4: 1, 17: 3, 19: 136, 36: 144, 40: 2, 48: 128, 52: 376, 53: 248,
         54: 272, 55: 400, 59: 152, 60: 160}
PATHS = {
    56: bytes.fromhex("0f00000000000000a521c14ca8625ce3020e") + b"EpochLowerTick",
    58: bytes.fromhex("0f000000000000002771e08ce64cf1e3020e") + b"EpochUpperTick",
    61: bytes.fromhex("0e00000000000000fb238dfab119a6eb020d") + b"EpochTickStep",
}
MODEL_SHA256 = "e79a57819ed450661c0370f2b308c22bb1d621646287f775455632f3c9222c37"
SOURCE_SHA256 = "114f2ea88a3ff8f5a04ffc89842fe409cb9d7c15b96247f45e144ba81ce56cc5"
SPANS_SHA256 = "0ac0e4c243786dcbdfa10b301c997135f9b9c16207ca25e34d8fe969e52f6992"


def fragments(code: bytes, model: str) -> None:
    if len(code) != loop.LENGTH*4:
        raise ValueError("wrong sweep image size")
    used = blocks(code, model, BLOCKS)
    if used != {(0x35, i) for i in WORDS} | {(0x34, i) for i in PATHS.keys() | {1, 2, 6, 39, 57}}:
        raise ValueError("unreviewed price sweep literal")
    _, prefix, rest = model.partition("inductive Cell")
    if sha256(definitions(prefix + rest).encode()).hexdigest() != MODEL_SHA256:
        raise ValueError("review sweep semantics, control or score correspondence")


def literals(artifact: bytes) -> None:
    loop.literals(artifact)
    for i in WORDS.keys() | PATHS.keys():
        a, b = unpack_from("<QQ", artifact, loop.DIRECTORY + 16 + 8*i)
        start, end = (loop.DIRECTORY + v % (1 << 56) for v in (a, b))
        if i in WORDS:
            expected = pack("<q", WORDS[i])
        else:
            data = STATE_PATH + PATHS[i]
            expected = pack(">HBI", 9, 1, len(data)) + data + iroha_hash(data)
        if a >> 56 != int(i in WORDS) or artifact[start:end] != expected:
            raise ValueError(f"changed auction sweep literal {i}")


def callables(artifact: bytes) -> None:
    # Each tuple schema counts both the tuple node and its typed leaves.
    def schema(types, tuple_result=False):
        return (b"CS1\0" + pack("<Q", len(types) + int(tuple_result))
                + (pack("<BI", 1, len(types)) if tuple_result else b"")
                + b"".join(bytes((5, i)) for i in types))

    for offset, pc, size, inputs, outputs in (
        (6197, 1003, 304, (), (0, 2, 2, 2)),
        (7079, 3611, 32, (2, 2), (2,)),
        (7315, 5851, 208, (0, 0, 0), (2, 2, 2)),
    ):
        a, b = schema(inputs), schema(outputs, len(outputs) > 1)
        row = pack("<BQBIB", 8, 4*pc, 4, size, len(a)) + a + bytes([len(b)]) + b
        if not artifact.startswith(bytes([len(row)]) + row, offset):
            raise ValueError(f"changed sweep callable at word {pc}")


def spans(mapping: list[dict]) -> list[tuple]:
    result = []
    for r in mapping:
        if any(r["pc_start"] < 4*(pc+n) and r["pc_end"] > 4*pc for pc, n in BLOCKS.values()):
            if r["source_path"] != loop.SOURCE:
                raise ValueError("unexpected source of price sweep instructions")
            result.append(tuple(r[k] for k in ("pc_start", "pc_end", "function_name", "source_kind",
                                               "byte_start", "byte_end")))
    return sorted(result)


def locations(budget: list[dict], mapping: list[dict], source: bytes) -> None:
    loop.locations(budget, mapping, source)
    rows = [r for r in budget if r["function_name"] == "quantity_distance"]
    if (len(rows) != 1 or rows[0]["source_path"] != loop.SOURCE
            or tuple(rows[0][k] for k in ("pc_start", "pc_end", "frame_bytes", "byte_start", "byte_end"))
            != (3611*4, 3649*4, 32, 3869, 4039)):
        raise ValueError("changed distance helper budget")
    if sha256(source[3869:4039] + source[13025:15239]).hexdigest() != SOURCE_SHA256:
        raise ValueError("changed distance or clearing source")
    if sha256(repr(spans(mapping)).encode()).hexdigest() != SPANS_SHA256:
        raise ValueError("changed auction price sweep source mapping")


def check(path: Path = loop.ARTIFACT) -> None:
    artifact = path.read_bytes()
    loop.image(artifact, loop.MODEL.read_text())
    fragments(artifact[loop.START:], MODEL.read_text())
    literals(artifact)
    callables(artifact)
    locations(*sidecars(path, artifact), loop.RETAINED.read_bytes())


if __name__ == "__main__":
    check()
    print("Checked 311 auction sweep and distance words, 20 literals and three callable frames")
