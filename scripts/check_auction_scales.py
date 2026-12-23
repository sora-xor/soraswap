#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Bind the two asset-definition reads and their nested option layouts."""
from hashlib import sha256
from pathlib import Path
from struct import pack, unpack_from

import check_auction_sweep as sweep
from check_auction_sweep import loop, blocks, definitions, iroha_hash, sidecars, STATE_PATH
from check_fill_posting import SCHEMA
from serve_contract_console import selected_iroha_root

MODEL = loop.MODEL.with_name("AuctionScales.lean")
BLOCKS = {"setup": (1003, 56), "helper": (160, 47)}
WORDS = {4: 1, 50: -304, 51: 296, 52: 376, 53: 248, 54: 272, 55: 400}
POINTERS = {
    12: (17, loop.INT + bytes.fromhex("05000000000000007744258c0a40236600010000001c")),
    32: (9, STATE_PATH + bytes.fromhex("12000000000000000baa183e94952b4c0211") + b"AuctionQuoteAsset"),
    33: (9, SCHEMA + bytes.fromhex("9f60661da8f1cf690008000000000000004b53563101000508")),
    38: (9, STATE_PATH + bytes.fromhex("1100000000000000bbdfdea57b63e48d0210") + b"AuctionBaseAsset"),
}
MODEL_SHA256 = "1d390afc98d175e7d1a4ca8e4922a1ac61cacac4d02566626d20a869cfd9c632"
SOURCE_SHA256 = "2ec2d28d8fdae574d738d929f2eb81a5ffcffb20b4133f7920c532eb0083fce1"
SPANS_SHA256 = "f243d1ad603e88d7d2231ac4b088ff66b1c4fcb67e6898774e08c043089b684c"

VIEW = """pub(super) fn asset_definition_result() -> Type {
    Type::Option(Box::new(Type::Struct {
        name: "kotodama::AssetDefinitionView".into(),
        fields: vec![
            ("id".into(), Type::AssetDefinitionId),
            ("name".into(), Type::String),
            ("description".into(), Type::Option(Box::new(Type::String))),
            ("owned_by".into(), Type::AccountId),
            ("total_quantity".into(), Type::Quantity),
            ("numeric_scale".into(), Type::Option(Box::new(Type::Int))),
            ("metadata".into(), Type::Json),
        ]
        .into(),
    }))
}"""


def layout(builtins: str) -> None:
    # Tag at 0, fields at 8,16,…,56. The sixth field is itself an Option.
    if (builtins.count("fn asset_definition_result(") != 1
            or "\n" + VIEW + "\n" not in builtins):
        raise ValueError("review the nested AssetDefinitionView option layout")


def fragments(code: bytes, model: str) -> None:
    if len(code) != 4*loop.LENGTH:
        raise ValueError("unexpected definition-query image size")
    used = blocks(code, model, BLOCKS)
    if used != {(0x34, i) for i in POINTERS.keys() | {3}} | {(0x35, i) for i in WORDS}:
        raise ValueError("unexpected definition-query literal")
    _, start, rest = model.partition("inductive Asset")
    if sha256(definitions(start + rest).encode()).hexdigest() != MODEL_SHA256:
        raise ValueError("review definition lookup, error or scale composition")


def frames(artifact: bytes) -> None:
    loop.literals(artifact)
    for i in POINTERS.keys() | WORDS.keys() | {3}:
        a, b = unpack_from("<QQ", artifact, loop.DIRECTORY + 16 + 8*i)
        item = artifact[loop.DIRECTORY+a%(1 << 56):loop.DIRECTORY+b%(1 << 56)]
        if i == 3:
            if b"AssetDefinitionMissing" + bytes([4, 35, 0, 0, 0]) not in item[7:-32]:
                raise ValueError("changed AssetDefinitionMissing descriptor")
            continue
        if i in POINTERS:
            tag, data = POINTERS[i]
            expected = pack(">HBI", tag, 1, len(data)) + data + iroha_hash(data)
        else:
            expected = pack("<q", WORDS[i])
        if a >> 56 != int(i in WORDS) or item != expected:
            raise ValueError(f"changed scale literal {i}")
    schema = bytes([67, 83, 49, 0]) + pack("<Q", 1) + bytes([5])
    arg, result = schema + bytes([8]), schema + bytes([0])
    row = pack("<BQBIB", 8, 4*160, 4, 48, len(arg)) + arg + bytes([len(result)]) + result
    if not artifact.startswith(bytes([len(row)]) + row, 5777):
        raise ValueError("changed asset_scale callable")
    sweep.callables(artifact)


def spans(mapping: list[dict]) -> list[tuple]:
    return sorted(tuple(r[k] for k in ("pc_start", "pc_end", "function_name", "source_path",
                                        "source_kind", "byte_start", "byte_end"))
                  for r in mapping if any(r["pc_start"] < 4*(pc+n) and r["pc_end"] > 4*pc
                                          for pc, n in BLOCKS.values()))


def locations(budget: list[dict], mapping: list[dict], source: bytes) -> None:
    rows = [r for r in budget if r["function_name"] == "asset_scale"]
    if (len(rows) != 1 or rows[0]["source_path"] != loop.SOURCE
            or tuple(rows[0][k] for k in ("pc_start", "pc_end", "frame_bytes", "byte_start", "byte_end"))
            != (640, 828, 48, 8774, 9000)):
        raise ValueError("changed asset_scale source or frame")
    if sha256(source[8774:9000] + source[13025:15239]).hexdigest() != SOURCE_SHA256:
        raise ValueError("changed scale lookup source")
    if sha256(repr(spans(mapping)).encode()).hexdigest() != SPANS_SHA256:
        raise ValueError("changed scale lookup spans")


def check(path: Path = loop.ARTIFACT) -> None:
    artifact = path.read_bytes()
    loop.image(artifact, loop.MODEL.read_text())
    root = selected_iroha_root(loop.ROOT)
    layout((root / "crates/kotodama_lang/src/verify/builtins.rs").read_text())
    fragments(artifact[loop.START:], MODEL.read_text())
    frames(artifact)
    locations(*sidecars(path, artifact), loop.RETAINED.read_bytes())


if __name__ == "__main__":
    check()
    print("Checked 103 auction scale words, definition query layout and ordered errors")
