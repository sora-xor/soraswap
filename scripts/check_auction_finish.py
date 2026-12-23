#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Bind compute_clearing after the sweep to the reviewed local image."""
from hashlib import sha256
from pathlib import Path
from struct import pack, unpack_from

import check_auction_loop as loop
from check_auction_totals import definitions
from check_fill_posting import STATE_PATH, blocks, iroha_hash, sidecars

MODEL = loop.MODEL.with_name("AuctionFinish.lean")
BLOCKS = {"emptyWords": (1121, 17), "midpointWords": (1324, 121), "returnWords": (1470, 16)}
MODEL_SHA256 = "dfed16acc01b3bf9eec6f3fd2befc585d79f816c7cfe7616860525f708f85fe4"
WORDS = {4: 1, 17: 3, 19: 136, 35: 4, 36: 144, 40: 2, 48: 128, 51: 296,
         52: 376, 53: 248, 54: 272, 55: 400, 62: 304}
POINTERS = {
    24: (0x11, bytes.fromhex("4e525430000007c039457363b9e1d36bbd31d93dec4a000500000000000000"
                             "3060c775e8934d63000100000002")),  # Int 2
    61: (9, STATE_PATH + bytes.fromhex("0e00000000000000fb238dfab119a6eb020d") + b"EpochTickStep"),
}
SPANS = (
    (1121, 1126, 14416, 14534), (1126, 1138, 14462, 14524),
    (1324, 1350, 14543, 14619), (1350, 1355, 14770, 15168),
    (1355, 1373, 14806, 14870), (1373, 1392, 14883, 14967),
    (1392, 1398, 14980, 15158), (1398, 1399, 13025, 15239),
    (1399, 1401, 14980, 15158), (1401, 1410, 15095, 15144),
    (1410, 1429, 14980, 15158), (1429, 1430, 13025, 15239),
    (1430, 1431, 14980, 15158), (1431, 1445, 15177, 15233),
    (1445, 1486, 13025, 15239),
)


def fragments(code: bytes, model: str) -> None:
    if len(code) != loop.LENGTH * 4:
        raise ValueError("wrong auction instruction count")
    used = blocks(code, model, BLOCKS)
    if used != {(0x34, i) for i in POINTERS.keys() | {1, 6, 39}} | {(0x35, i) for i in WORDS}:
        raise ValueError("unreviewed price selection literals")
    _, start, rest = model.partition("def program")
    if sha256(definitions(start + rest).encode()).hexdigest() != MODEL_SHA256:
        raise ValueError("review changed finish interpreter or branch tree")


def literals(artifact: bytes) -> None:
    loop.literals(artifact)  # Includes the integer schema and both typed zeros.
    for i in WORDS.keys() | POINTERS.keys():
        a, b = unpack_from("<QQ", artifact, loop.DIRECTORY + 16 + 8*i)
        start, end = (loop.DIRECTORY + (v % (1 << 56)) for v in (a, b))
        item = artifact[start:end]
        if i in WORDS:
            if a >> 56 != 1 or item != pack("<q", WORDS[i]):
                raise ValueError(f"changed finish word literal {i}")
            continue
        tag, payload = POINTERS[i]
        if a >> 56 != 0 or item != pack(">HBI", tag, 1, len(payload)) + payload + iroha_hash(payload):
            raise ValueError(f"changed finish pointer literal {i}")


def callables(artifact: bytes) -> None:
    def cs(nodes, data):
        return b"CS1\0" + pack("<Q", nodes) + data

    qty = b"\x05\x02"
    # Empty argument table, product of one Int and three Quantity leaves.
    result = cs(5, pack("<BI", 1, 4) + b"\x05\x00" + qty*3)
    for offset, pc, frame, arg, out in (
            (6197, 1003, 304, cs(0, b""), result),
            (7079, 3611, 32, cs(2, qty*2), cs(1, qty))):
        row = pack("<BQBIB", 8, 4*pc, 4, frame, len(arg)) + arg + bytes([len(out)]) + out
        if not artifact.startswith(bytes([len(row)]) + row, offset):
            raise ValueError(f"changed price selection callable at word {pc}")


def locations(budget: list[dict], mapping: list[dict], source: bytes) -> None:
    loop.locations(budget, mapping, source)
    distance = [r for r in budget if r["function_name"] == "quantity_distance"]
    if (len(distance) != 1 or distance[0]["source_path"] != loop.SOURCE
            or tuple(distance[0][k] for k in ("pc_start", "pc_end", "frame_bytes", "byte_start", "byte_end"))
            != (3611*4, 3649*4, 32, 3869, 4039)):
        raise ValueError("changed quantity_distance budget")
    for start, end, low, high in SPANS:
        rows = [r for r in mapping if r["pc_start"] < end*4 and r["pc_end"] > start*4]
        kind = "function" if low == 13025 else "statement"
        if (len(rows) != 1 or rows[0]["source_path"] != loop.SOURCE
                or rows[0]["function_name"] != "compute_clearing" or rows[0]["source_kind"] != kind
                or tuple(rows[0][k] for k in ("pc_start", "pc_end", "byte_start", "byte_end"))
                != (4*start, 4*end, low, high)):
            raise ValueError(f"changed finish source span at word {start}")
    if (sha256(source[13025:15239]).hexdigest()
            != "5de47963e30fd0c362353c4ef47fd49c28e40f5fc79a73aa9911bb4b2ad2abcb"
            or sha256(source[3869:4039]).hexdigest()
            != "cbea9418c164aa7172faac2f7c0697e830c5a253814eb74385c1f5474bf26da2"):
        raise ValueError("changed compute_clearing or quantity_distance")


def check(path: Path = loop.ARTIFACT) -> None:
    artifact = path.read_bytes()
    loop.image(artifact, loop.MODEL.read_text())  # Includes totals_at_tick callable.
    fragments(artifact[loop.START:], MODEL.read_text())
    literals(artifact)
    callables(artifact)
    locations(*sidecars(path, artifact), loop.RETAINED.read_bytes())


if __name__ == "__main__":
    check()
    print("Checked 154 auction finish words, midpoint calls and four-field return")
