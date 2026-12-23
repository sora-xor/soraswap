#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Bind manual and native auction close paths to the compiled image and ABI."""
from hashlib import sha256
from pathlib import Path
from struct import pack, unpack_from

from check_auction_sweep import loop, blocks, definitions, iroha_hash, sidecars, STATE_PATH
from check_fill_posting import NAME

MODEL = loop.MODEL.with_name("AuctionDispatch.lean")
BLOCKS = {"activeCode": (1, 31), "manualCode": (866, 18), "implCode": (884, 110),
          "triggerCode": (994, 9), "nativeCode": (2614, 79)}
WORDS = {4: 1, 35: 4, 46: 0, 47: 5, 48: 128}
POINTERS = {
    0: (9, STATE_PATH + bytes.fromhex("0c00000000000000cd8d3ec34b7ed511020b") + b"EpochStatus"),
    22: (9, STATE_PATH + bytes.fromhex("0d0000000000000064c598a9483fbc5b020c") + b"EpochEndSlot"),
    28: (9, STATE_PATH + bytes.fromhex("1000000000000000f3b519999cab1972020f") + b"EpochOrderCount"),
    49: (3, NAME + bytes.fromhex("1d000000000000001468af4c36a3fe6e021c") + b"soraswap_epoch_auction_close"),
}
# CNTR offset, word range, frame, leaf types, name, original source extent
CALLS = (
    (5607, 1, 37, 48, (), None, "assert_active_epoch", 4539, 4641),
    (6016, 783, 83, 96, (0, 2, 2, 2, 0), None, "close_current_epoch", 8127, 8626),
    (6068, 866, 18, 48, (), None, "close_epoch", 27520, 27598),
    (6110, 884, 110, 128, (0,), None, "close_epoch_impl", 16338, 17269),
    (6154, 994, 9, 16, (), 6, "close_trigger_name", 3567, 3707),
    (6747, 2614, 79, 64, (), None, "native_epoch_auction_close", 27604, 27977),
)
MODEL_SHA256 = "5053280034c7beedfe3db04c33cff127325edc90bd9f7c1e292630c4060b4c60"
SOURCE_SHA256 = "87d8f08fc42bd27e2ccde27a213bf4874f7a0fe6f7493cb132944d4badb2837f"
SPANS_SHA256 = "304c184b004900587c024dc1f23188a78a5c72ad5ddcc73613a7906e5e25b3ce"


def fragments(code: bytes, model: str) -> None:
    if len(code) != 4*loop.LENGTH:
        raise ValueError("changed close image size")
    used = blocks(code, model, BLOCKS)
    if used != ({(0x34, i) for i in POINTERS.keys() | {1, 2, 3, 6, 39}}
                | {(0x35, i) for i in WORDS}):
        raise ValueError("changed close dispatch literals")
    _, start, rest = model.partition("inductive Key")
    if sha256(definitions(start + rest).encode()).hexdigest() != MODEL_SHA256:
        raise ValueError("review the auction dispatch interpreter and its composition")


def schema(args: tuple) -> bytes:
    return b"CS1\0" + pack("<Q", len(args)) + b"".join(bytes((5, t)) for t in args)


def frames(artifact: bytes) -> None:
    loop.literals(artifact)
    for i in POINTERS.keys() | WORDS.keys() | {3}:
        a, b = unpack_from("<QQ", artifact, loop.DIRECTORY + 16 + 8*i)
        item = artifact[loop.DIRECTORY+a%(1 << 56):loop.DIRECTORY+b%(1 << 56)]
        if i == 3:
            for name, code in ((b"EpochNotActive", 7), (b"EpochNotClosed", 8)):
                if name + bytes([4, code, 0, 0, 0]) not in item[7:-32]:
                    raise ValueError("changed auction close error descriptor")
            continue
        if i in POINTERS:
            tag, data = POINTERS[i]
            expected = pack(">HBI", tag, 1, len(data)) + data + iroha_hash(data)
        else:
            expected = pack("<q", WORDS[i])
        if a >> 56 != int(i in WORDS) or item != expected:
            raise ValueError(f"changed dispatch literal {i}")
    for offset, pc, _, size, inputs, leaf, *_ in CALLS:
        arg = schema(inputs)
        result = schema((leaf,)) if leaf is not None else b"CS1\0" + pack("<Q", 1) + bytes([6])
        row = pack("<BQBIB", 8, 4*pc, 4, size, len(arg)) + arg + bytes([len(result)]) + result
        if not artifact.startswith(bytes([len(row)]) + row, offset):
            raise ValueError(f"changed close callable at word {pc}")


def spans(mapping: list[dict]) -> list[tuple]:
    return sorted(tuple(r[k] for k in ("pc_start", "pc_end", "function_name", "source_path",
                                        "source_kind", "byte_start", "byte_end"))
                  for r in mapping if any(r["pc_start"] < 4*(pc+n) and r["pc_end"] > 4*pc
                                          for pc, n in BLOCKS.values()))


def locations(budget: list[dict], mapping: list[dict], source: bytes) -> None:
    chunks = []
    for _, pc, count, size, _, _, name, start, end in CALLS:
        rows = [r for r in budget if r["function_name"] == name]
        if (len(rows) != 1 or rows[0]["source_path"] != loop.SOURCE
                or tuple(rows[0][k] for k in ("pc_start", "pc_end", "frame_bytes", "byte_start", "byte_end"))
                != (4*pc, 4*(pc+count), size, start, end)):
            raise ValueError(f"changed location or frame for {name}")
        chunks.append(source[start:end])
    if sha256(b"".join(chunks)).hexdigest() != SOURCE_SHA256:
        raise ValueError("changed close dispatch source")
    if sha256(repr(spans(mapping)).encode()).hexdigest() != SPANS_SHA256:
        raise ValueError("changed close dispatch spans")


def check(path: Path = loop.ARTIFACT) -> None:
    artifact = path.read_bytes()
    loop.image(artifact, loop.MODEL.read_text())
    fragments(artifact[loop.START:], MODEL.read_text())
    frames(artifact)
    locations(*sidecars(path, artifact), loop.RETAINED.read_bytes())


if __name__ == "__main__":
    check()
    print("Checked 247 auction close words, dispatch frames, errors and trigger name")
