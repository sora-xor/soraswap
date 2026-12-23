#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Pin the C10 fee-credit implementation and its three getters."""

from pathlib import Path
import re
from struct import pack, unpack_from

import check_fill_posting as posting

reader = posting.reader
MODEL = posting.MODEL.with_name("FillCredit.lean")
BLOCKS = {"creditCode": (posting.FEE_PC, 134), "supplyCode": (1644, 55),
          "baseGetter": (3052, 62), "quoteGetter": (3114, 62)}
# Getter PC, caller PC and compact CNTR record offset.
CALLS = ((1644, 2333, 12881), (3052, 2352, 13643), (3114, 2395, 13695))
WORDS = {1: 1, 13: 2}
POINTERS = {
    6: ".lit 6",
    9: ".lit 9",
    19: ".lit 19",
    21: ".name .shares",
    41: ".lit 41",
    37: ".quantity none",
    47: ".name .base",
    48: ".lit 48",
    49: ".name .quote",
    63: ".growth none",
}

# Additional reviewed Norito frames. The posting gate checks all descriptors
# and TLV hashes plus slots 6, 9, 19 and 37. Slot 41 is Int 28, slot 63
# Decimal 0. KSV1 tuple node 1 of arity 2 has Quantity and Decimal leaves.
FRAMES = {
    21: (3, posting.NAME + bytes.fromhex("0f00000000000000ccfa648ae6bca35a020e")
         + b"BinShareSupply"),
    41: (0x11, bytes.fromhex("4e525430000007c039457363b9e1d36bbd31d93dec4a000500000000000000"
                             "7744258c0a40236600010000001c")),
    47: (3, posting.NAME + bytes.fromhex("0e000000000000009fb4f2d98493fee1020d")
         + b"BinFeePotBase"),
    48: (9, bytes.fromhex("4e5254300000fc53d3df38f3b4bbbab5515e64168313001500000000000000"
                          "7a4e4a69ee9610d9000d00000000000000") + b"KSV1\x03\0\x01\x02\0\x05\x02\x05\x01"),
    49: (3, posting.NAME + bytes.fromhex("0f00000000000000cd0d18e07eb5aaf1020e")
         + b"BinFeePotQuote"),
    63: (0x12, bytes.fromhex("4e5254300000ba2ffed52e4d8ee16f17efefe1828524000500000000000000"
                             "35e043eedfd2e4cb000000000000")),
}


def literals(artifact: bytes) -> None:
    posting.literals(artifact)
    directory = posting.DIRECTORY
    entries = unpack_from(f"<{posting.COUNT}Q", artifact, directory + 16)
    for index in [*WORDS, *POINTERS]:
        kind, start = divmod(entries[index], 1 << 56)
        end = entries[index + 1] % (1 << 56)
        data = artifact[directory + start:directory + end]
        if index in WORDS:
            if kind != 1 or data != pack("<q", WORDS[index]):
                raise ValueError(f"changed credit scalar literal {index}")
        else:
            expected = FRAMES[index] if index in FRAMES else posting.ALL_POINTERS[index]
            if kind != 0 or (unpack_from(">H", data)[0], data[7:-32]) != expected:
                raise ValueError(f"changed credit pointer literal {index}")


def fragments(code: bytes, model: str) -> None:
    used = posting.c10_blocks(code, model, BLOCKS)
    model = re.sub(r"/-.*?-/|--[^\n]*", "", model, flags=re.DOTALL)
    if used != {(0x34, i) for i in POINTERS} | {(0x35, i) for i in WORDS}:
        raise ValueError("unreviewed credit literal use")
    for name, ty, cases in (("word", "Nat", WORDS),
                            ("literal", "Cell", {i: f"({c})" for i, c in POINTERS.items()})):
        expected = [f"  | {i} => some {v}" for i, v in cases.items()] + ["  | _ => none"]
        found = re.findall(rf"^def {name} : Nat → Option {ty}\n((?:  \| [^\n]+\n)+)",
                           model, re.MULTILINE)
        if len(found) != 1 or found[0].splitlines() != expected:
            raise ValueError(f"Lean credit literal table {name} changed")
    for usage in (
        "a = .direction ∧ b = .lit 9", "reg s 12 ≠ .lit 41 ∨ reg s 13 ≠ .raw 2",
        "a = .lit 6 ∧ reg s 12 = .raw 1", "a = .lit 48 ∧ reg s 12 = .raw 2",
        "a = .lit (if t = .shares then 19 else 48)",
    ):
        if usage not in " ".join(model.split()):
            raise ValueError(f"Lean credit literal use changed at {usage}")


def callable_roots(artifact: bytes) -> None:
    posting.callable_roots(artifact)
    inputs = b"CS1\0" + pack("<Q", 1) + b"\x05\0"
    for pc, caller, offset in CALLS:
        # CS1 forest with a single quantity or (quantity, decimal) tuple.
        if pc == 1644:
            output = b"CS1\0" + pack("<Q", 1) + b"\x05\x02"
        else:
            output = b"CS1\0" + pack("<Q", 3) + b"\x01" + pack("<I", 2) + b"\x05\x02\x05\x01"
        row = pack("<BQBIB", 8, 4 * pc, 4, 48, len(inputs)) + inputs + bytes([len(output)]) + output
        if not artifact.startswith(bytes([len(row)]) + row, offset):
            raise ValueError(f"changed getter CNTR at word {pc}")
        if posting.jump(artifact, caller) != (0x46, 1, pc):
            raise ValueError(f"changed getter call at word {caller}")


BODIES = {
    "credit_bin_fee": ("creditCode", 128, b"""fn credit_bin_fee(int _ id, quantity _ fee, int _ base_input)
        ensures(
            forall(AssetDefinitionId coin: ledger::asset::total_supply(asset_definition: coin) ==
                old(ledger::asset::total_supply(asset_definition: coin)))
        )
        ensures(BinShareSupply.get(id).unwrap_or(0) == old(BinShareSupply.get(id).unwrap_or(0)))
        ensures(
            VaultAccount == old(VaultAccount)
        )
        ensures(
            BaseAsset == old(BaseAsset)
        )
        ensures(
            QuoteAsset == old(QuoteAsset)
        )
    {
        if fee == zero_quantity() { return; }
        let growth = fee.ratio_round(divisor: bin_share_supply_value(id), scale: 28, mode: Rounding::floor);
        if base_input == 1 {
            let old = fees_base(id);
            BinFeePotBase[id] = (old.0 + fee, old.1 + growth);
        } else {
            let old = fees_quote(id);
            BinFeePotQuote[id] = (old.0 + fee, old.1 + growth);
        }
    }"""),
    "bin_share_supply_value": ("supplyCode", 48, b"""fn bin_share_supply_value(int _ bin_id) -> quantity {
        return BinShareSupply.get(bin_id).unwrap_or(zero_quantity());
    }"""),
    "fees_base": ("baseGetter", 48, b"""fn fees_base(int _ bin_id) -> (quantity, decimal) {
        return BinFeePotBase.get(bin_id).unwrap_or((zero_quantity(), zero_decimal()));
    }"""),
    "fees_quote": ("quoteGetter", 48, b"""fn fees_quote(int _ bin_id) -> (quantity, decimal) {
        return BinFeePotQuote.get(bin_id).unwrap_or((zero_quantity(), zero_decimal()));
    }"""),
}


def locations(budget: list[dict], mapping: list[dict], source: bytes) -> None:
    for fn, (block, frame, body) in BODIES.items():
        first, count = BLOCKS[block]
        start, end = first * 4, (first + count) * 4
        rows = [r for r in budget if r["function_name"] == fn]
        if (len(rows) != 1 or rows[0]["source_path"] != posting.SOURCE
                or (rows[0]["pc_start"], rows[0]["pc_end"], rows[0]["frame_bytes"])
                != (start, end, frame)
                or source[rows[0]["byte_start"]:rows[0]["byte_end"]].split() != body.split()):
            raise ValueError(f"compiled budget or source changed for {fn}")
        lo, hi = rows[0]["byte_start"], rows[0]["byte_end"]
        pc = start
        for entry in mapping:
            if entry["pc_start"] >= end or entry["pc_end"] <= start:
                continue
            if (entry["source_path"] != posting.SOURCE or entry["function_name"] != fn
                    or entry["pc_start"] != pc or entry["pc_end"] <= pc
                    or not lo <= entry["byte_start"] < entry["byte_end"] <= hi):
                raise ValueError(f"inconsistent source map for {fn}")
            pc = entry["pc_end"]
        if pc != end:
            raise ValueError(f"incomplete source map for {fn}")


def check(path: Path = reader.ARTIFACT) -> None:
    artifact = path.read_bytes()
    reader.check(artifact, reader.MODEL.read_text())
    fragments(artifact[-4 * reader.LENGTH:], MODEL.read_text())
    literals(artifact)
    callable_roots(artifact)
    locations(*posting.sidecars(path, artifact), (reader.ROOT / posting.SOURCE).read_bytes())


if __name__ == "__main__":
    check()
    print("Checked 313 C10 credit and getter words, 12 literals and 4 DLMM callable signatures")
