#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Check the indexed auction row reads, private call frames and nominal abort."""
from hashlib import sha256
from pathlib import Path
from struct import pack, unpack_from

import check_auction_loop as loop
from check_auction_totals import definitions
from check_fill_posting import NAME, SCHEMA, STATE_PATH, blocks, iroha_hash, sidecars

MODEL = loop.MODEL.with_name("AuctionReads.lean")
BLOCKS = {
    "abortWords": (32, 6), "existsWords": (69, 55), "helper": (2895, 27),
    "decodeEpoch": (2923, 14), "restoreEpoch": (2938, 12),
    "indexWords": (5964, 37), "decodeName": (6002, 14), "statusWords": (6017, 49),
    "activeWords": (6170, 34),
}
MODEL_SHA256 = "6eaeb20050a0bdc1a287a4cd611e1ed613567cef332b339a0919a1a121a1d164"
WORDS = {4: 1, 59: 152, 60: 160, 88: 288, 89: 200, 90: 328, 91: 280}
POINTERS = {
    7: (9, SCHEMA + bytes.fromhex("ac3ee9e22c321f12000800000000000000") + b"KSV1\x01\x00\x05\x0c"),
    8: (3, NAME + bytes.fromhex("0b0000000000000027df83c8de80fea2020a") + b"OrderOwner"),
    9: (3, NAME + bytes.fromhex("0b00000000000000e4f414dc93d83534020a") + b"OrderEpoch"),
    21: (3, NAME + bytes.fromhex("0c000000000000003224e7a3762a7b73020b") + b"OrderStatus"),
    63: (9, STATE_PATH + bytes.fromhex("0800000000000000a48597777960ccd40207") + b"EpochId"),
    83: (3, NAME + bytes.fromhex("0d00000000000000e0c17a9ad376729e020c") + b"OrderByIndex"),
}


def fragments(code: bytes, model: str) -> None:
    if len(code) != loop.LENGTH * 4:
        raise ValueError("wrong auction instruction count")
    used = blocks(code, model, BLOCKS)
    if used != ({(0x34, i) for i in POINTERS.keys() | {1, 2, 3, 6}}
                | {(0x35, i) for i in WORDS}):
        raise ValueError("unexpected read literal references")
    _, start, rest = model.partition("def program")
    if sha256(definitions(start + rest).encode()).hexdigest() != MODEL_SHA256:
        raise ValueError("review changed auction read interpreter or continuation")


def literals(artifact: bytes) -> None:
    # This also checks the LTLB extents and shared schema, int and error
    # literals at slots 1, 2, 6 and 3.
    loop.literals(artifact)
    for i in WORDS.keys() | POINTERS.keys() | {3}:
        a, b = unpack_from("<QQ", artifact, loop.DIRECTORY + 16 + 8*i)
        start, end = (loop.DIRECTORY + (v % (1 << 56)) for v in (a, b))
        item = artifact[start:end]
        if i in WORDS:
            if a >> 56 != 1 or item != pack("<q", WORDS[i]):
                raise ValueError(f"changed auction read word literal {i}")
            continue
        if i == 3:
            if b"OrderMissing\x04" + pack("<I", 24) not in item[7:-32]:
                raise ValueError("missing order rejection descriptor")
            continue
        tag, payload = POINTERS[i]
        if a >> 56 != 0 or item != pack(">HBI", tag, 1, len(payload)) + payload + iroha_hash(payload):
            raise ValueError(f"changed auction read pointer literal {i}")


def callables(artifact: bytes) -> None:
    # Both helpers receive a single Name. The inner one returns Unit
    # and the outer one returns an Int. Each result occupies one word.
    arg = b"CS1\0" + pack("<Q", 1) + b"\x05\x06"
    for offset, pc, frame, node in ((5691, 69, 64, b"\x06"), (6881, 2895, 80, b"\x05\x00")):
        result = b"CS1\0" + pack("<Q", 1) + node
        row = pack("<BQBIB", 8, 4*pc, 4, frame, len(arg)) + arg + bytes([len(result)]) + result
        if not artifact.startswith(bytes([len(row)]) + row, offset):
            raise ValueError(f"changed auction read callable at word {pc}")


def locations(budget: list[dict], mapping: list[dict], source: bytes) -> None:
    loop.locations(budget, mapping, source)
    for name, start, end, frame, low, high in (
            ("assert_order_exists", 69, 124, 64, 4647, 4854),
            ("order_epoch_value", 2895, 2960, 80, 5034, 5177)):
        found = [r for r in budget if r["function_name"] == name]
        if (len(found) != 1 or found[0]["source_path"] != loop.SOURCE
                or tuple(found[0][k] for k in ("pc_start", "pc_end", "frame_bytes", "byte_start", "byte_end"))
                != (start*4, end*4, frame, low, high)
                or not source[low:high].startswith(f"fn {name}(".encode())):
            raise ValueError(f"changed budget for {name}")

    # The abort site is shared with assert_active_epoch. Guard order and
    # code identity are checked separately in the compiled caller.
    for start, count in BLOCKS.values():
        name = ("assert_active_epoch" if start == 32 else "assert_order_exists" if start == 69
                else "order_epoch_value" if start < 5964 else "totals_at_tick")
        for pc in range(start, start+count):
            rows = [r for r in mapping if r["pc_start"] < 4*(pc+1) and r["pc_end"] > 4*pc]
            if (len(rows) != 1 or rows[0]["function_name"] != name or rows[0]["source_path"] != loop.SOURCE
                    or rows[0]["pc_start"] % 4 or rows[0]["pc_end"] % 4):
                raise ValueError(f"changed callable mapping at word {pc}")

    for start, end, statement in (
        (77, 95, b"require(OrderOwner.contains(order_id), EpochAuctionError::OrderMissing);"),
        (95, 113, b"require(OrderEpoch.contains(order_id), EpochAuctionError::OrderMissing);"),
        (2903, 2909, b"assert_order_exists(order_id);"),
        (2909, 2934, b"return OrderEpoch.get(order_id).unwrap_or(0);"),
        (5985, 6013, b'let order_id = OrderByIndex.get(index).unwrap_or(Name::parse("missing"));'),
        (6019, 6047, source[12350:12919]), (6179, 6202, source[12350:12919]),
    ):
        rows = [r for r in mapping if (r["pc_start"], r["pc_end"]) == (4*start, 4*end)]
        if (len(rows) != 1 or rows[0]["source_kind"] != "statement"
                or source[rows[0]["byte_start"]:rows[0]["byte_end"]] != statement):
            raise ValueError(f"changed source read at word {start}")


def check(path: Path = loop.ARTIFACT) -> None:
    artifact = path.read_bytes()
    loop.image(artifact, loop.MODEL.read_text())
    fragments(artifact[loop.START:], MODEL.read_text())
    literals(artifact)
    callables(artifact)
    locations(*sidecars(path, artifact), loop.RETAINED.read_bytes())


if __name__ == "__main__":
    check()
    print("Checked 248 additional auction read, helper call and nominal abort words")
