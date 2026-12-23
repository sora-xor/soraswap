#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Bind AuctionLoop to the local baseline epoch auction and compiler sidecars."""
from hashlib import sha256
from pathlib import Path
from struct import pack, unpack_from

import check_auction_errors as errors
import check_fill_posting as posting

ROOT = Path(__file__).resolve().parents[1]
ARTIFACT = ROOT / "artifacts/baseline/batch_amm/epoch_auction.to"
MODEL = errors.MODEL.with_name("AuctionLoop.lean")
SOURCE = "contracts/batch_amm/epoch_auction.ko"
# The source this image was compiled from. See formal/baseline/README.md.
RETAINED = ROOT / "formal/baseline/epoch_auction.ko"
RETAINED_SHA256 = "6573d2316afcafd6d392e74806929e2bba67089399987a8abbde2952a58428a1"
HEADER, DIRECTORY, COUNT, START, LENGTH = 49, 10299, 94, 17905, 6342
IMAGE_SHA256 = "4ef49b442c4b2726dce496272edfa87c4708d76bdeb860f1da641c94ea558e00"
MODEL_SHA256 = "d3c6bc6ceecc8d96c0697949e6680ada3baa1f406e730a75da735447a0c7bf3e"
BLOCKS = {
    "callSweep": (1152, 1), "callMid": (1386, 1), "present": (5925, 3),
    "missing": (5928, 6), "initial": (5934, 7), "limitTest": (5941, 5),
    "addIndex": (5946, 7), "readStop": (5953, 6), "breakAt": (5959, 5),
    "sideTest": (6117, 5), "bid": (6122, 10), "savePair": (6132, 4),
    "addOne": (6136, 7), "rotate": (6143, 9), "ask": (6233, 10), "skip": (6243, 7),
    "least": (6250, 5), "useBid": (6255, 2), "publish": (6257, 8), "useAsk": (6285, 3),
}

# Canonical Norito frames. Reuse the identical integer schema, Int 1,
# Quantity 0, and StatePath prefix from the pool artifact.
INT = bytes.fromhex("4e525430000007c039457363b9e1d36bbd31d93dec4a00")
POINTERS = {
    1: posting.ALL_POINTERS[6],
    2: posting.ALL_POINTERS[9],
    6: (0x11, INT + bytes.fromhex("04000000000000004b9f1b1e3586a5f40000000000")),
    39: posting.ZERO_QUANTITY,
    57: (0x11, INT + bytes.fromhex("0500000000000000ca474436758e7ff3000100000040")),
    64: (9, posting.STATE_PATH + bytes.fromhex("0f00000000000000eeb83d7d68163b9a020e")
         + b"NextOrderIndex"),
}
ERROR_SHA256 = "b368057edadd09eee51e229fc7b2e2f1ae53446bae8f87c57d91d2a63be74810"


def fragments(code: bytes, model: str) -> None:
    if len(code) != LENGTH * 4:
        raise ValueError("wrong auction instruction count")
    used = posting.blocks(code, model, BLOCKS)
    if used != {(0x34, i) for i in POINTERS.keys() | {3}} | {(0x35, 17)}:
        raise ValueError("changed auction loop literal slots")
    # Pin the manually reviewed partial interpreter and body interface.
    # The literal instruction lists themselves are compared word-for-word above.
    _, start, rest = model.partition("inductive Cell")
    defs = errors.totals.definitions(start + rest)
    if sha256(defs.encode()).hexdigest() != MODEL_SHA256:
        raise ValueError("review changed auction loop interpreter or assumptions")


def literals(artifact: bytes) -> None:
    if (len(artifact) != START + LENGTH * 4 or not artifact.startswith(b"IVM\0\x01\x01")
            or artifact[HEADER:HEADER+4] != b"CNTR"
            or HEADER + 8 + unpack_from("<I", artifact, HEADER+4)[0] != DIRECTORY):
        raise ValueError("changed auction image or CNTR framing")
    magic, count, pad, size = unpack_from("<4sIII", artifact, DIRECTORY)
    start = DIRECTORY + 16 + 8 * COUNT
    end = start + size
    if (magic != b"LTLB" or count != COUNT or pad != (HEADER-end) % 4
            or end + pad != START or any(artifact[end:START])):
        raise ValueError("changed auction literal directory boundary")
    entries = [divmod(v, 1 << 56) for v in unpack_from(f"<{COUNT}Q", artifact, DIRECTORY+16)]
    offsets = [DIRECTORY + v for _, v in entries] + [end]
    if offsets[0] != start or any(a >= b for a, b in zip(offsets, offsets[1:])):
        raise ValueError("changed auction literal extents")
    for i in POINTERS.keys() | {3, 17}:
        kind, _ = entries[i]
        item = artifact[offsets[i]:offsets[i+1]]
        if i == 17:
            if kind != 1 or item != pack("<Q", 3):
                raise ValueError("changed result width literal")
            continue
        if kind != 0 or len(item) < 39:
            raise ValueError(f"invalid pointer literal {i}")
        tag, version, length = unpack_from(">HBI", item)
        payload = item[7:-32]
        if version != 1 or length != len(payload) or posting.iroha_hash(payload) != item[-32:]:
            raise ValueError(f"invalid literal envelope {i}")
        if i == 3:
            if (tag != 9 or sha256(payload).hexdigest() != ERROR_SHA256
                    or b"EpochAuction::EpochAuctionError" not in payload
                    or b"OrderIndexCorrupt\x04" + pack("<I", 28) not in payload):
                raise ValueError("changed OrderIndexCorrupt descriptor")
        elif (tag, payload) != POINTERS[i]:
            raise ValueError(f"changed auction pointer literal {i}")


def image(artifact: bytes, model: str) -> None:
    literals(artifact)
    fragments(artifact[START:], model)
    # Private callable row. CS1 inputs are three Int leaves and the result
    # is a product of three Quantity leaves in a 208-byte local frame.
    args = b"CS1\0" + pack("<Q", 3) + bytes([5, 0]) * 3
    result = b"CS1\0" + pack("<QBI", 4, 1, 3) + bytes([5, 2]) * 3
    row = pack("<BQBIB", 8, 5851*4, 4, 208, len(args)) + args + bytes([len(result)]) + result
    if not artifact.startswith(bytes([len(row)]) + row, 7315):
        raise ValueError("changed totals_at_tick callable")
    if sha256(artifact).hexdigest() != IMAGE_SHA256:
        raise ValueError("auction image changed outside the reviewed fragments")


# Half-open instruction and source byte ranges in this generation. The
# minimum test is attributed to the inlined helper by the compiler.
SPANS = (
    (1138, 1158, 13591, 13671), (1373, 1392, 14883, 14967),
    (5925, 5935, 11915, 12010), (5935, 5941, 11677, 13019),
    (5941, 5946, 12019, 12929), (5946, 5953, 12057, 12084),
    (5953, 5964, 12097, 12162), (5964, 5985, 12175, 12251),
    (6064, 6066, 12350, 12919), (6117, 6122, 12744, 12905),
    (6122, 6129, 12779, 12810), (6129, 6136, 11677, 13019),
    (6136, 6143, 12019, 12929), (6143, 6151, 11677, 13019),
    (6151, 6152, 12019, 12929), (6233, 6239, 12856, 12887),
    (6239, 6242, 11677, 13019), (6242, 6243, 12744, 12905),
    (6243, 6249, 11677, 13019), (6249, 6250, 12350, 12919),
    (6250, 6255, 3782, 3835), (6255, 6257, 11677, 13019),
    (6257, 6285, 12938, 13013), (6285, 6288, 11677, 13019),
)


def locations(budget: list[dict], mapping: list[dict], source: bytes) -> None:
    if sha256(source).hexdigest() != RETAINED_SHA256:
        raise ValueError("changed retained auction source")
    errors.models(errors.MODEL.read_text())
    for name, lo, hi, frame, start, end in (("totals_at_tick", 5851, 6288, 208, 11677, 13019),
                                            ("compute_clearing", 1003, 1486, 304, 13025, 15239)):
        rows = [r for r in budget if r["function_name"] == name]
        if (len(rows) != 1 or rows[0]["source_path"] != SOURCE
                or (rows[0]["pc_start"], rows[0]["pc_end"], rows[0]["frame_bytes"])
                != (4*lo, 4*hi, frame)
                or (rows[0]["byte_start"], rows[0]["byte_end"]) != (start, end)
                or not source[start:end].startswith(f"fn {name}(".encode())):
            raise ValueError(f"changed {name} budget")
    for lo, hi, start, end in SPANS:
        name = "compute_clearing" if lo < 5851 else "min_quantity" if lo == 6250 else "totals_at_tick"
        kind = "function" if start == 11677 else "statement"
        rows = [r for r in mapping if r["pc_start"] < hi*4 and r["pc_end"] > lo*4]
        if (len(rows) != 1 or rows[0]["source_path"] != SOURCE or rows[0]["source_kind"] != kind
                or rows[0]["function_name"] != name
                or tuple(rows[0][k] for k in ("pc_start", "pc_end", "byte_start", "byte_end"))
                != (4*lo, 4*hi, start, end)):
            raise ValueError(f"changed auction source span at word {lo}")
    if (sha256(source[11677:13019]).hexdigest()
            != "0b57ae251795daed738d5ea698153d497f7a51ea828c4f08938f410cee25dfbe"
            or b" ".join(source[3782:3835].split()) != b"if left <= right { return left; }"
            or not source[13591:13671].startswith(b"let totals = totals_at_tick(tick: tick,")
            or not source[14883:14967].startswith(b"let totals = totals_at_tick(tick: midpoint,")):
        raise ValueError("changed auction source coordinates")


def check(path: Path = ARTIFACT) -> None:
    artifact = path.read_bytes()
    image(artifact, MODEL.read_text())
    locations(*posting.sidecars(path, artifact), RETAINED.read_bytes())


if __name__ == "__main__":
    check()
    print("Checked 111 auction words, 8 literals and totals_at_tick callable and source spans")
