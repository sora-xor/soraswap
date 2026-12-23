#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Pin DLMM fill admission, fee calculation, slot writes and publication."""

from hashlib import sha256
import re
from struct import pack, unpack_from

import check_fill_entry as entry

posting = entry.posting
reader = entry.reader
MODEL = entry.MODEL.with_name("FillPush.lean")
EXIT = entry.MODEL.with_name("FillExit.lean")
EXIT_BLOCKS = {"frameCode": (7134, 22), "allocateCode": (7310, 21), "exitCode": (7383, 67)}
EXIT_WORDS = {8: 3}
BLOCKS = {"checkCode": (7701, 18), "updateCode": (7719, 34), "appendCode": (7753, 29),
          "unwrapCode": (7782, 24), "totalCode": (7806, 16), "elseCode": (7885, 32),
          "adjustCode": (2991, 34), "multiplierCode": (3025, 27)}
WORDS = {1: 1, 13: 2}
# The other three TLVs (error descriptor, integer one and quantity zero)
# are checked in check_fill_posting. These are Int 28, Decimal 1e6 and 1.
LITERALS = {
    41: (0x11, "4e525430000007c039457363b9e1d36bbd31d93dec4a000500000000000000"
               "7744258c0a40236600010000001c"),
    42: (0x12, "4e5254300000ba2ffed52e4d8ee16f17efefe1828524000800000000000000"
               "2124914db2af96ca000300000040420f00"),
    43: (0x12, "4e5254300000ba2ffed52e4d8ee16f17efefe1828524000600000000000000"
               "f541369a1e85596400010000000100"),
}
FUNCTIONS = {
    "fee_adjusted_amount": (2991, 3025, 64, "c57214843075f1adb1bc81fd8c5b63ae8826e6c1dc8460e7b82126c0de3231da"),
    "fee_multiplier": (3025, 3052, 32, "6e880470f3245f677621810e10399307377d8cece4a8320e02fa991d6835ace0"),
    "swap_plan": (7134, 7988, 368, "97cd0b42b3315a08f4d9fae0ed3aa5e7041a6f5cb1b884cf5f132ef4f407f607"),
}
STATEMENTS = {
    (7310, 7320): "var List<(int, quantity, quantity, quantity), 64> fills = [];",
    (7388, 7395): "let amount_used = amount_in - amount_remaining;",
    (7395, 7405): "require(amount_used > zero_quantity(), DlmmPoolError::InsufficientInputUsed);",
    (7405, 7409): "if require_full_fill == 1 { require(amount_used == amount_in, DlmmPoolError::PartialFill); }",
    (7409, 7419): "require(amount_used == amount_in, DlmmPoolError::PartialFill);",
    (7419, 7429): "require(amount_out >= min_out, DlmmPoolError::Slippage);",
    (7429, 7450): "return (amount_used, amount_out, fills);",
    (3000, 3025): "return amount_in.mul_div_round(",
    (3030, 3037): "let fee = decimal::from_int(fee_pips);",
    (3037, 3052): "return (scale - fee) / scale;",
    (7708, 7719): "let net_used = fee_adjusted_amount(",
    (7719, 7727): "let next_in = reserve_in + net_used;",
    (7727, 7732): "let next_out = reserve_out - output;",
    (7806, 7813): "amount_remaining = amount_remaining - gross_used;",
    (7813, 7816): "amount_out = amount_out + output;",
}
for bounds in [(7701, 7706), (7707, 7708), (7885, 7888), (7889, 7890), (7916, 7917)]:
    STATEMENTS[bounds] = "if gross_used > zero_quantity() && output > zero_quantity()"
for bounds in [(7732, 7736), (7739, 7743), (7746, 7781), (7782, 7793), (7795, 7806),
               (7893, 7894), (7897, 7899), (7900, 7909), (7911, 7912)]:
    STATEMENTS[bounds] = "fills.try_push((current_bin,"


def fragments(image: bytes, model: str) -> None:
    model = re.sub(r"/-.*?-/|--[^\n]*", "", model, flags=re.DOTALL)
    used = posting.c10_blocks(image[-4 * reader.LENGTH:], model, BLOCKS)
    if used != ({(0x34, i) for i in (4, 9, 37, 41, 42, 43)} | {(0x35, i) for i in WORDS}):
        raise ValueError("unexpected publication literals")
    table = ["def literal : Nat → Option Nat"]
    table += [f"  | {i} => some {n}" for i, n in WORDS.items()]
    table.append("  | _ => none")
    if model.count("\n".join(table) + "\n") != 1:
        raise ValueError("changed publication frame offsets")
    posting.literals(image)
    for i in WORDS.keys() | LITERALS.keys():
        first, last = unpack_from("<QQ", image, posting.DIRECTORY + 16 + 8*i)
        item = image[posting.DIRECTORY + first % (1 << 56):posting.DIRECTORY + last % (1 << 56)]
        if i in WORDS:
            if first >> 56 != 1 or int.from_bytes(item, "little", signed=True) != WORDS[i]:
                raise ValueError(f"changed frame literal {i}")
        else:
            tag, raw = LITERALS[i]
            if first >> 56 != 0 or int.from_bytes(item[:2], "big") != tag or item[7:-32] != bytes.fromhex(raw):
                raise ValueError(f"changed scale or multiplier literal {i}")


def planner(image: bytes, model: str) -> None:
    model = re.sub(r"/-.*?-/|--[^\n]*", "", model, flags=re.DOTALL)
    used = posting.c10_blocks(image[-4 * reader.LENGTH:], model, EXIT_BLOCKS)
    if used != ({(0x34, i) for i in (0, 4, 9, 37)} | {(0x35, i) for i in EXIT_WORDS}):
        raise ValueError("unexpected planner literals")
    posting.literals(image)
    for i, n in EXIT_WORDS.items():
        kind, offset = divmod(unpack_from("<Q", image, posting.DIRECTORY + 16 + 8*i)[0], 1 << 56)
        if kind != 1 or unpack_from("<q", image, posting.DIRECTORY + offset)[0] != n:
            raise ValueError(f"changed allocation or frame literal {i}")
        if model.count(f"| .literal 0x35 x {i} => return put t x (.raw {n})") != 1:
            raise ValueError(f"changed planner literal interpretation {i}")
    start, end = (posting.DIRECTORY + x % (1 << 56) for x in
                  unpack_from("<QQ", image, posting.DIRECTORY + 16 + 4*8))
    for code, name in enumerate((b"InsufficientInputUsed", b"PartialFill", b"Slippage"), 29):
        if name + b"\x04" + pack("<I", code) not in image[start:end]:
            raise ValueError(f"wrong swap rejection {code}")


def locations(budget: list[dict], mapping: list[dict], source: bytes) -> None:
    for fn, (start, end, size, digest) in FUNCTIONS.items():
        rows = [r for r in budget if r["function_name"] == fn]
        if (len(rows) != 1 or rows[0]["source_path"] != posting.SOURCE
                or (rows[0]["pc_start"], rows[0]["pc_end"], rows[0]["frame_bytes"]) != (4*start, 4*end, size)
                or sha256(b" ".join(source[rows[0]["byte_start"]:rows[0]["byte_end"]].split())).hexdigest() != digest):
            raise ValueError(f"changed publication function {fn}")
    for (lo, hi), text in STATEMENTS.items():
        rows = [r for r in mapping if r["pc_start"] < 4*hi and r["pc_end"] > 4*lo]
        fn = next(k for k, (start, end, *_) in FUNCTIONS.items() if start <= lo < end)
        if 7388 <= lo < 7429:
            fn = "checked_swap_debit"
        if (len(rows) != 1 or rows[0]["source_path"] != posting.SOURCE or rows[0]["function_name"] != fn
                or rows[0]["source_kind"] != "statement" or (rows[0]["pc_start"], rows[0]["pc_end"]) != (4*lo, 4*hi)
                or not b" ".join(source[rows[0]["byte_start"]:rows[0]["byte_end"]].split()).startswith(text.encode())
                or (fn == "checked_swap_debit" and
                    b" ".join(source[rows[0]["byte_start"]:rows[0]["byte_end"]].split()) != text.encode())):
            raise ValueError(f"changed publication statement at word {lo}")


def check(path=reader.ARTIFACT) -> None:
    entry.check(path)
    image = path.read_bytes()
    fragments(image, MODEL.read_text())
    planner(image, EXIT.read_text())
    locations(*posting.sidecars(path, image), (reader.ROOT / posting.SOURCE).read_bytes())


if __name__ == "__main__":
    check()
    print("Checked 324 C10 fill producer words and 29 compiler statement ranges")
