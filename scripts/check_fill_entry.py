#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Bind the public swap selectors and swap_direction prologue to the local pool."""

from hashlib import sha256
import re
from struct import pack, unpack_from

import check_fill_posting as posting

reader = posting.reader
MODEL = posting.MODEL.with_name("FillEntry.lean")
BLOCKS = {"directionCode": (6758, 44), "genericCode": (6971, 89),
          "directBase": (7060, 37), "directQuote": (7097, 37)}
WORDS = {5: 6}
ZERO = bytes.fromhex("4e525430000007c039457363b9e1d36bbd31d93dec4a000400000000000000"
                     "4b9f1b1e3586a5f40000000000")
# Swap plan returns one tuple of two quantities and a bounded list of
# at most 64 tuples of Int and three Quantities. See CS1 in ivm_abi/src/call.
PLAN = bytes.fromhex("010300000005020502044001040000000500050205020502")
CNTR_SHA256 = "aadd9498f3419e24848e763714b5747dbd0eb1ff92aa018f6a3a2fd3797c1b62"
PUBLIC = ((5078, 5555), (5555, 5970), (5970, 6386))
ROOTS = (
    ("swap_exact_in", 15279, 6971, 7060, 160, (8, 2, 2)),
    ("swap_exact_in_base", 15328, 7060, 7097, 112, (2, 2)),
    ("swap_exact_in_quote", 15375, 7097, 7134, 112, (2, 2)),
    ("swap_plan", 15422, 7134, 7988, 368, (2, 2, 0, 0)),
)
# Normalized signatures include all public guards and balance postconditions.
HEADERS = {
    "swap_exact_in": "e14d4d8e327b3a4b60ace75750f1be6b8e38f04c849e84f3906816d7b627fd1b",
    "swap_exact_in_base": "cb7f256ebb7bced65f3a160bbc9f6281b6bba8531c1dd3fcabde77c07ec35c03",
    "swap_exact_in_quote": "4d22fff4ba3974fe4d3f08ac66a5c47a07d813321b8d537b89facd1cb1524392",
}
SOURCE = {
    (6781, 6796): ("swap_direction", "let plan = swap_plan(amount_in, min_out, "
                   "require_full_fill, base_input);"),
    (6796, 6802): ("swap_direction", "var last_traded = ActiveBin;"),
    (6991, 7005): ("swap_exact_in_impl", "let base_input = input_asset == BaseAsset ? 1 : 0;"),
    (7006, 7010): ("swap_exact_in_impl",
                   "if base_input == 0 { require(input_asset == QuoteAsset, DlmmPoolError::AssetNotInPool); }"),
    (7010, 7029): ("swap_exact_in_impl",
                   "require(input_asset == QuoteAsset, DlmmPoolError::AssetNotInPool);"),
    (7029, 7042): ("swap_exact_in_impl",
                   "return swap_direction( trader: trader, recipient: recipient, "
                   "amount_in: amount_in, min_out: min_out, require_full_fill: require_full_fill, "
                   "base_input: base_input, );"),
}
GENERIC = ("return swap_exact_in_impl( trader: context::authority(), recipient: context::authority(), "
           "input_asset: input_asset, amount_in: amount_in, min_out: min_out, require_full_fill: 0, );")
SOURCE[7059, 7060] = SOURCE[6991, 7005]
for bounds in ((6987, 6991), (7042, 7058)):
    SOURCE[bounds] = ("swap_exact_in", GENERIC)
for start, suffix, flag in ((7069, "base", 1), (7106, "quote", 0)):
    SOURCE[start, start + 28] = ("swap_exact_in_" + suffix,
                                "return swap_direction( trader: context::authority(), "
                                "recipient: context::authority(), amount_in: amount_in, min_out: "
                                f"min_out, require_full_fill: 1, base_input: {flag}, );")


def literals(artifact: bytes, model: str) -> None:
    posting.literals(artifact)
    used = posting.c10_blocks(artifact[-4 * reader.LENGTH:], model, BLOCKS)
    model = re.sub(r"/-.*?-/|--[^\n]*", "", model, flags=re.DOTALL)
    if used != ({(0x34, i) for i in (0, 4, 6, 9, 34, 58, 59, 60)}
                | {(0x35, i) for i in WORDS.keys() | {1, 8, 17}}):
        raise ValueError("unexpected swap entry literals")

    def literal(i: int) -> tuple[int, bytes]:
        a, b = unpack_from("<QQ", artifact, posting.DIRECTORY + 16 + i * 8)
        start, end = (posting.DIRECTORY + (v % (1 << 56)) for v in (a, b))
        return a >> 56, artifact[start:end]

    for i, n in WORDS.items():
        text = f"| .literal 0x35 x {i} => return put t x (.raw {n})"
        if literal(i) != (1, pack("<q", n)) or model.count(text) != 1:
            raise ValueError(f"changed swap scalar {i}")
    for usage in (
        "reg s 10 = .lit 34", "reg s 10 = .lit 6 ∧ reg s 11 = .recVal .active",
        "reg s 11 ≠ .lit 0", ".lit 0 => return put t 10 (.raw 1)",
        ".lit 9 => return put t 10 (.raw 0)", "reg s 10 ≠ .lit 4",
        ".lit (if full then 9 else 0),.lit (if base then 9 else 0)",
    ):
        if usage not in " ".join(model.split()):
            raise ValueError(f"Lean entry literal use changed at {usage}")
    tlv = pack(">HBI", 0x11, 1, len(ZERO)) + ZERO + posting.iroha_hash(ZERO)
    if literal(0) != (0, tlv) or b"AssetNotInPool\x04" + pack("<I", 28) not in literal(4)[1][7:-32]:
        raise ValueError("changed integer zero or asset error")


def callable_roots(artifact: bytes) -> None:
    for name, offset, pc, _, frame, args in ROOTS:
        inputs = b"CS1\0" + pack("<Q", len(args)) + b"".join(bytes([5, k]) for k in args)
        shape = (9, PLAN) if name == "swap_plan" else (1, b"\x05\x02")
        result = b"CS1\0" + pack("<Q", shape[0]) + shape[1]
        row = pack("<BQBIB", 8, pc * 4, 4, frame, len(inputs)) + inputs + bytes([len(result)]) + result
        if not artifact.startswith(bytes([len(row)]) + row, offset):
            raise ValueError(f"changed CNTR callable for {name}")
    for pc, rd, target in ((6790, 1, 7134), (7028, 0, 96), (7040, 1, 6758),
                           (7059, 0, 7006), (7085, 1, 6758), (7122, 1, 6758)):
        if posting.jump(artifact, pc) != (0x46, rd, target):
            raise ValueError(f"changed swap entry jump at word {pc}")
    # Compact EmbeddedEntrypointDescriptor rows are separate from the
    # callable records. Pin the entire dispatch directory, including all
    # names, parameter schemas, access hints and the count of entrypoints.
    for (lo, hi), (name, _, pc, *_) in zip(PUBLIC, ROOTS[:3], strict=True):
        row = artifact[lo:hi]
        label = name.encode()
        if (not row[2:].startswith(bytes([len(label) + 1, len(label)]) + label)
                or row.count(b"\x0e\x01\0\0\0\x09\x08AssetOps") != 1
                or not row.endswith(b"\x08" + pack("<Q", pc * 4))):
            raise ValueError(f"changed public name, policy or PC for {name}")
    if sha256(artifact[posting.HEADER:posting.DIRECTORY]).hexdigest() != CNTR_SHA256:
        raise ValueError("changed reviewed pool CNTR")


def locations(budget: list[dict], mapping: list[dict], source: bytes) -> None:
    for name, _, pc, end, frame, _ in ROOTS:
        rows = [r for r in budget if r["function_name"] == name]
        if len(rows) != 1 or rows[0]["source_path"] != posting.SOURCE or (
                rows[0]["pc_start"], rows[0]["pc_end"], rows[0]["frame_bytes"]) != (pc*4, end*4, frame):
            raise ValueError(f"changed budget for {name}")
        decl = b" ".join(source[rows[0]["byte_start"]:rows[0]["byte_end"]].split()).split(b"{", 1)[0]
        signature = (b"authorize(AssetOps) -> quantity ensures(result >= min_out) ensures(amount_in > 0) "
                     b"ensures( forall(AssetDefinitionId coin: ledger::asset::total_supply(asset_definition: coin) "
                     b"== old(ledger::asset::total_supply(asset_definition: coin))) ) ")
        if name != "swap_plan" and (not decl.startswith(f"kotoage fn {name}(".encode())
                                    or signature not in decl
                                    or sha256(decl).hexdigest() != HEADERS[name]):
            raise ValueError(f"changed public authorization for {name}")
    for (lo, hi), (fn, statement) in SOURCE.items():
        rows = [r for r in mapping if r["pc_start"] < 4*hi and r["pc_end"] > 4*lo]
        if (len(rows) != 1 or rows[0]["function_name"] != fn or rows[0]["source_kind"] != "statement"
                or rows[0]["source_path"] != posting.SOURCE
                or (rows[0]["pc_start"], rows[0]["pc_end"]) != (lo*4, hi*4)
                or b" ".join(source[rows[0]["byte_start"]:rows[0]["byte_end"]].split()) != statement.encode()):
            raise ValueError(f"changed compiler statement at word {lo}")


def check(path=reader.ARTIFACT) -> None:
    posting.check(path)
    image = path.read_bytes()
    literals(image, MODEL.read_text())
    callable_roots(image)
    locations(*posting.sidecars(path, image), (reader.ROOT / posting.SOURCE).read_bytes())


if __name__ == "__main__":
    check()
    print("Checked 207 C10 DLMM entry words, public swap authority bindings and plan ABI")
