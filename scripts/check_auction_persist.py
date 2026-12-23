#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Check the two private closing helpers and their typed storage paths."""
from hashlib import sha256
from pathlib import Path
from struct import pack, unpack_from

import check_auction_reads as reads
from check_auction_reads import loop, sidecars, definitions, blocks, STATE_PATH, NAME, iroha_hash
from check_fill_posting import QUANTITY_SCHEMA

MODEL = loop.MODEL.with_name("AuctionPersist.lean")
BLOCKS = {"closeWords": (783, 83), "persistWords": (3438, 173)}
MODEL_SHA256 = "027844d31507cd432d143933ab0de67309fb053982b99813f45dd0228d592bc2"
WORDS = {4: 1, 46: 0}
FIELDS = {
    0: "EpochStatus",
    41: "EpochClearingTick",
    42: "EpochClearingBase",
    43: "EpochBidBaseAtClearing",
    44: "EpochAskBaseAtClearing",
    45: "EpochLastCloseSlot",
}
SCALARS = {0: "cd8d3ec34b7ed511", 41: "4da55301ea67b1b7", 42: "dd07dbe39efcd085",
           43: "dd5f425a4785b99e", 44: "5502889b656dac79", 45: "d9f301e5ea970915"}
ARCHIVES = {70: (0, "932eb37adfafbf68"), 76: (41, "d135bcda8e7243f0"),
            77: (42, "dc0ac8e83588e3ed"), 78: (43, "984f140289ddc829"), 79: (44, "2301ab5496b69bab")}
SPANS = (
    (783, 798, 8127, 8626), (798, 806, 8328, 8362), (806, 814, 8371, 8405),
    (814, 822, 8414, 8460), (822, 830, 8469, 8515), (830, 838, 8524, 8556),
    (838, 847, 8565, 8581), (847, 852, 8590, 8620), (852, 866, 8127, 8626),
    (3438, 3444, 7718, 8121), (3444, 3455, 7761, 8115), (3455, 3484, 7790, 7829),
    (3484, 3513, 7842, 7893), (3513, 3542, 7906, 7957), (3542, 3571, 7970, 8031),
    (3571, 3600, 8044, 8105), (3600, 3611, 7718, 8121),
)


def path(prefix: bytes, checksum: str, name: str) -> bytes:
    return (prefix + pack("<Q", len(name)+1) + bytes.fromhex(checksum)
            + bytes([2, len(name)]) + name.encode("ascii"))


POINTERS = {
    24: (0x11, bytes.fromhex("4e525430000007c039457363b9e1d36bbd31d93dec4a000500000000000000"
                             "3060c775e8934d63000100000002")),  # Int 2
    30: QUANTITY_SCHEMA,
    **{i: (9, path(STATE_PATH, checksum, FIELDS[i])) for i, checksum in SCALARS.items()},
    **{i: (3, path(NAME, checksum, FIELDS[k] + "ById")) for i, (k, checksum) in ARCHIVES.items()},
}


def fragments(code: bytes, model: str) -> None:
    if len(code) != 4*loop.LENGTH:
        raise ValueError("wrong auction instruction count")
    used = blocks(code, model, BLOCKS)
    if used != ({(0x34, i) for i in POINTERS.keys() | {1, 6, 63}} | {(0x35, i) for i in WORDS}):
        raise ValueError("unreviewed persistence literal")
    _, start, rest = model.partition("def program")
    if sha256(definitions(start + rest).encode()).hexdigest() != MODEL_SHA256:
        raise ValueError("review changed closing interpreter or journal")


def literals(artifact: bytes) -> None:
    reads.literals(artifact)  # Includes EpochId, Int schema and Int 0.
    for i in WORDS.keys() | POINTERS.keys():
        a, b = unpack_from("<QQ", artifact, loop.DIRECTORY + 16 + 8*i)
        start, end = (loop.DIRECTORY + (v % (1 << 56)) for v in (a, b))
        item = artifact[start:end]
        if i in WORDS:
            if a >> 56 != 1 or item != pack("<q", WORDS[i]):
                raise ValueError(f"changed persistence word literal {i}")
            continue
        tag, payload = POINTERS[i]
        if a >> 56 != 0 or item != pack(">HBI", tag, 1, len(payload)) + payload + iroha_hash(payload):
            raise ValueError(f"changed persistence pointer literal {i}")


def callables(artifact: bytes) -> None:
    # Both Unit callables return a one-word result.
    result = b"CS1\0" + pack("<Q", 1) + b"\x06"
    for offset, pc, frame, inputs in ((6016, 783, 96, (0, 2, 2, 2, 0)), (7037, 3438, 64, ())):
        arg = b"CS1\0" + pack("<Q", len(inputs)) + b"".join(bytes([5, k]) for k in inputs)
        row = pack("<BQBIB", 8, 4*pc, 4, frame, len(arg)) + arg + bytes([len(result)]) + result
        if not artifact.startswith(bytes([len(row)]) + row, offset):
            raise ValueError(f"changed closing callable at word {pc}")


def locations(budget: list[dict], mapping: list[dict], source: bytes) -> None:
    for name, start, end, frame, low, high in (
            ("close_current_epoch", 783, 866, 96, 8127, 8626),
            ("persist_current_epoch_state", 3438, 3611, 64, 7718, 8121)):
        found = [r for r in budget if r["function_name"] == name]
        if (len(found) != 1 or found[0]["source_path"] != loop.SOURCE
                or tuple(found[0][k] for k in ("pc_start", "pc_end", "frame_bytes", "byte_start", "byte_end"))
                != (start*4, end*4, frame, low, high)):
            raise ValueError(f"changed budget for {name}")
    for start, end, low, high in SPANS:
        rows = [r for r in mapping if r["pc_start"] < end*4 and r["pc_end"] > start*4]
        kind = "function" if low in (7718, 8127) else "statement"
        name = "close_current_epoch" if start < 866 else "persist_current_epoch_state"
        if (len(rows) != 1 or rows[0]["source_path"] != loop.SOURCE
                or rows[0]["function_name"] != name or rows[0]["source_kind"] != kind
                or tuple(rows[0][k] for k in ("pc_start", "pc_end", "byte_start", "byte_end"))
                != (4*start, 4*end, low, high)):
            raise ValueError(f"changed closing source span at word {start}")
    if sha256(source[7718:8626]).hexdigest() != "3785a310104b12742f1caa6895f2ec7de437da39cc5c3f008bebd35140b32d19":
        raise ValueError("changed auction closing helpers")


def check(path: Path = loop.ARTIFACT) -> None:
    artifact = path.read_bytes()
    loop.image(artifact, loop.MODEL.read_text())
    reads.fragments(artifact[loop.START:], reads.MODEL.read_text())
    fragments(artifact[loop.START:], MODEL.read_text())
    literals(artifact)
    callables(artifact)
    locations(*sidecars(path, artifact), loop.RETAINED.read_bytes())


if __name__ == "__main__":
    check()
    print("Checked 256 auction persistence words and the scalar and archive paths")
