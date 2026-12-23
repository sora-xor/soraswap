#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Bind the C10 DLMM fill posting and asset transfer tail to the local pool."""

from hashlib import blake2b, sha256
import json
from pathlib import Path
import re
from struct import pack, unpack_from

import check_fill_reader as reader
from contract_toolchain import compiler_outputs

MODEL = reader.MODEL.with_name("FillPosting.lean")
PAYMENTS = MODEL.with_name("FillPayments.lean")
SOURCE = "contracts/dlmm/dlmm_pool.ko"
BLOCKS = {"cursorInit": (6806, 2), "baseCode": (6824, 17), "quoteCode": (6841, 17),
          "callCode": (6858, 9), "cursorSave": (6869, 2)}
PAYMENT_BLOCKS = {"debitCode": (6872, 70), "alternatives": (6955, 16),
                  "moveCode": (4257, 59), "moveReturn": (4316, 9),
                  "abortCode": (96, 6), "debitReturn": (6942, 13)}
INPUT = b"let input_asset = base_input == 1 ? BaseAsset : QuoteAsset;"
OUTPUT = b"let output_asset = base_input == 1 ? QuoteAsset : BaseAsset;"
TRANSFER = (b"ledger::asset::transfer( source: source, destination: destination, "
            b"asset_definition: asset, amount: amount, );")
REQUIRE = b"require(source != destination, DlmmPoolError::CustodySelfTransfer);"
STATEMENTS = {
    (4271, 4275): b"if amount > zero_quantity() { " + REQUIRE + b" " + TRANSFER + b" }",
    (4275, 4289): REQUIRE,
    (4289, 4311): TRANSFER,
    (6824, 6841): b"BinReserveBase[id] = fill.1;",
    (6841, 6858): b"BinReserveQuote[id] = fill.2;",
    (6858, 6867): b"credit_bin_fee(id, fill.3, base_input);",
    (6872, 6881): b"ActiveBin = last_traded;",
    (6881, 6891): INPUT,
    (6892, 6902): OUTPUT,
    (6903, 6920): (b"move_asset_if_needed( source: trader, destination: VaultAccount, "
                   b"asset: input_asset, amount: amount_used, );"),
    (6920, 6937): (b"move_asset_if_needed( source: VaultAccount, destination: recipient, "
                   b"asset: output_asset, amount: amount_out, );"),
    (6937, 6955): b"return amount_out;",
    (6955, 6961): INPUT,
    (6962, 6963): INPUT,
    (6963, 6969): OUTPUT,
    (6970, 6971): OUTPUT,
}
HEADER = 48
DIRECTORY = 18485
COUNT = 81
FEE_PC = 2304
MOVE_PC = 4257
# C10 encodes the frame offsets in the instructions. Only the return
# and argument counts use scalar literals in these blocks.
WORDS = {1: 1, 8: 3}
PAYMENT_WORDS = {17: 4}
ALL_WORDS = WORDS | PAYMENT_WORDS

# Exact Norito frames from this build. ivm_abi/src/pointer_abi.rs assigns
# Name=3 and NoritoBytes=9. state_value.rs uses KSV1, one little-endian
# u16 node count, then Leaf=5 followed by Int=0 or Quantity=2.
SCHEMA = bytes.fromhex("4e5254300000fc53d3df38f3b4bbbab5515e64168313001000000000000000")
NAME = bytes.fromhex("4e5254300000b73a6bf4d29e5b67bc7360d7dc5ea5b900")
STATE_PATH = bytes.fromhex("4e5254300000fe6e03efc4490c1fa46d8100ceef899d00")
# The auction uses the same typed frames at its own literal indices.
QUANTITY_SCHEMA = (9, SCHEMA + bytes.fromhex("a27c384af640ea6a000800000000000000")
                   + b"KSV1\x01\x00\x05\x02")
ZERO_QUANTITY = (0x10, bytes.fromhex("4e5254300000e4769984c81ce0e8b678f2eb06274ee3000500000000000000"
                                     "35e043eedfd2e4cb000000000000"))
POINTERS = {
    6: (".schema false", 9, SCHEMA + bytes.fromhex("f9dc78e2a1766e9e000800000000000000")
         + b"KSV1\x01\x00\x05\x00"),
    18: (".name .base", 3, NAME + bytes.fromhex("0f00000000000000b69711d02e6469df020e")
         + b"BinReserveBase"),
    19: (".schema true", *QUANTITY_SCHEMA),
    20: (".name .quote", 3, NAME + bytes.fromhex("10000000000000001523f79300fd372c020f")
         + b"BinReserveQuote"),
}
# KSV1 leaf codes 7 and 8 are AccountId and AssetDefinitionId. State
# paths are NoritoBytes. The two numeric frames encode Int 1 and Quantity 0.
PAYMENT_POINTERS = {
    9: (0x11, bytes.fromhex("4e525430000007c039457363b9e1d36bbd31d93dec4a000500000000000000"
                             "049f20de01e9e724000100000001")),
    15: (9, STATE_PATH + bytes.fromhex("0d000000000000009d0fb73dd76b3fcd020c") + b"VaultAccount"),
    16: (9, SCHEMA + bytes.fromhex("fe7d10b6cccf14a2000800000000000000") + b"KSV1\x01\x00\x05\x07"),
    34: (9, STATE_PATH + bytes.fromhex("0a00000000000000875ad6541b0404b80209") + b"ActiveBin"),
    37: ZERO_QUANTITY,
    58: (9, STATE_PATH + bytes.fromhex("0a0000000000000014fc3b0d50287eff0209") + b"BaseAsset"),
    59: (9, SCHEMA + bytes.fromhex("9f60661da8f1cf69000800000000000000") + b"KSV1\x01\x00\x05\x08"),
    60: (9, STATE_PATH + bytes.fromhex("0b00000000000000df16be565aa5b3ba020a") + b"QuoteAsset"),
}
ALL_POINTERS = {i: pair[1:] for i, pair in POINTERS.items()} | PAYMENT_POINTERS
ERROR_SHA256 = "573831dbe9b562de4e112ef9c406f6e160160582e020b294972820105585c2c7"


def iroha_hash(data: bytes) -> bytes:
    digest = bytearray(blake2b(data, digest_size=32).digest())
    digest[-1] |= 1  # iroha_crypto::Hash::prehashed
    return bytes(digest)


def literals(artifact: bytes) -> None:
    """Follow the exact ordered CNTR/LTLB framing in ivm_abi/src/metadata.rs."""
    if (len(artifact) < DIRECTORY + 16 + COUNT * 8
            or artifact[HEADER:HEADER + 4] != b"CNTR"
            or HEADER + 8 + unpack_from("<I", artifact, HEADER + 4)[0] != DIRECTORY):
        raise ValueError("expected the reviewed C10 CNTR boundary")
    magic, count, pad, size = unpack_from("<4sIII", artifact, DIRECTORY)
    start = DIRECTORY + 16 + COUNT * 8
    end = start + size
    if (magic != b"LTLB" or count != COUNT or pad != (HEADER - end) % 4
            or end + pad != len(artifact) - reader.LENGTH * 4 or any(artifact[end:end + pad])):
        raise ValueError("unexpected LTLB header, padding or executable boundary")
    # The descriptor high byte gives the kind, low 56 bits the offset
    # relative to LTLB. The next descriptor bounds this entry's bytes.
    entries = [divmod(raw, 1 << 56) for raw in
               unpack_from(f"<{COUNT}Q", artifact, DIRECTORY + 16)]
    offsets = [DIRECTORY + relative for _, relative in entries] + [end]
    if offsets[0] != start or any(i >= j for i, j in zip(offsets, offsets[1:])):
        raise ValueError("invalid LTLB descriptor order or extent")
    for i, (kind, _) in enumerate(entries):
        item = artifact[offsets[i]:offsets[i + 1]]
        if kind == 1:
            if len(item) != 8 or i in ALL_POINTERS or i == 4:
                raise ValueError(f"invalid scalar literal {i}")
            if i in ALL_WORDS and unpack_from("<q", item)[0] != ALL_WORDS[i]:
                raise ValueError(f"changed scalar literal {i}")
        elif kind == 0 and len(item) >= 39 and i not in ALL_WORDS:
            tag, version, length = unpack_from(">HBI", item)
            payload = item[7:-32]
            if version != 1 or length != len(payload) or iroha_hash(payload) != item[-32:]:
                raise ValueError(f"invalid TLV framing or hash at literal {i}")
            if i in ALL_POINTERS and (tag, payload) != ALL_POINTERS[i]:
                raise ValueError(f"changed pointer literal {i}")
            if i == 4 and (tag != 9 or sha256(payload).hexdigest() != ERROR_SHA256
                           or b"DlmmPool::DlmmPoolError" not in payload
                           or not payload.endswith(b"CustodySelfTransfer\x04" + pack("<I", 44))):
                raise ValueError("changed custody error descriptor at literal 4")
        else:
            raise ValueError(f"invalid kind or width at literal {i}")


def blocks(code: bytes, model: str, ranges: dict[str, tuple[int, int]]) -> set[tuple[int, int]]:
    used = set()
    for name, (pc, count) in ranges.items():
        matches = re.findall(rf"^def {name} : List Nat :=\s*\[([^\]]+)\]$", model, re.MULTILINE)
        if len(matches) != 1:
            raise ValueError(f"missing or ambiguous Lean instruction block {name}")
        tokens = [w.strip() for w in matches[0].split(",")]
        if any(not re.fullmatch(r"0x[0-9a-f]{8}", w) for w in tokens):
            raise ValueError(f"expected literal hexadecimal instructions in {name}")
        words = tuple(int(w, 16) for w in tokens)
        if words != unpack_from(f"<{count}I", code, 4 * pc):
            raise ValueError(f"compiled pool instructions differ at {name} (word {pc})")
        used.update((w >> 24, w & 0xffff) for w in words if w >> 24 in (0x34, 0x35))
    return used


def c10_blocks(code: bytes, model: str, ranges: dict[str, tuple[int, int]]) -> set[tuple[int, int]]:
    if len(code) != 4 * reader.LENGTH:
        raise ValueError("wrong C10 pool instruction count")
    used = blocks(code, re.sub(r"/-.*?-/|--[^\n]*", "", model, flags=re.DOTALL), ranges)
    for pc, count in ranges.values():
        for w in unpack_from(f"<{count}I", code, 4 * pc):
            if w >> 24 in (0x34, 0x35) and w & 0x70000:
                raise ValueError("reserved bits set in C10 literal instruction")
    return used


def fragments(code: bytes, posting: str, payments: str) -> None:
    """Check each reviewed definition, including the Lean literal interpretations."""
    model, tail = (re.sub(r"/-.*?-/|--[^\n]*", "", text, flags=re.DOTALL)
                   for text in (posting, payments))
    for text, ranges, pointers, scalars in (
        (posting, BLOCKS, set(POINTERS), set(WORDS)),
        (payments, PAYMENT_BLOCKS, {4, 6, *PAYMENT_POINTERS}, {1, *PAYMENT_WORDS}),
    ):
        used = c10_blocks(code, text, ranges)
        if used != {(0x34, i) for i in pointers} | {(0x35, i) for i in scalars}:
            raise ValueError("unreviewed LDLIT or LDI64 slot")
    for name, ty, cases in (("ptr", "Cell", {k: f"({v[0]})" for k, v in POINTERS.items()}),
                            ("word", "Nat", WORDS)):
        expected = [f"  | {i} => some {v}" for i, v in cases.items()] + ["  | _ => none"]
        found = re.findall(rf"^def {name} : Nat → Option {ty}\n((?:  \| [^\n]+\n)+)",
                           model, re.MULTILINE)
        if len(found) != 1 or found[0].splitlines() != expected:
            raise ValueError(f"Lean literal table {name} changed")
    expected = ["def literal (i : Nat) : Option Nat :=", "  match i with"]
    expected += [f"  | {i} => some {v}" for i, v in PAYMENT_WORDS.items()]
    expected.append("  | _ => FillPosting.word i")
    if tail.count("\n".join(expected) + "\n") != 1:
        raise ValueError("Lean payment word table changed")
    # The payment interpreter uses slot numbers directly at host boundaries.
    for usage in (
        "a = .lit 6 ∧ b = .addr 232", "a = .lit 34 ∧ b = .recVal .cursor",
        "a = .data .direction ∧ b = .lit 9", ".lit 58 => some Input.base",
        ".lit 60 => some Input.quote", ".lit 15 => some Input.vault",
        ".lit (if x = .vault then 16 else 59)", ".data .used,.lit 37 => some c.debit",
        ".data .paid,.lit 37 => some c.payout", ".raw 0 | .data _ | .lit 4 => some s",
        "reg s 10 = .lit 4 ∧ reg s 11 = .raw 44",
    ):
        if usage not in " ".join(tail.split()):
            raise ValueError(f"Lean payment literal use changed at {usage}")


def jump(artifact: bytes, pc: int) -> tuple[int, int, int]:
    # C10 JAL has a five-bit link register and a signed 19-bit
    # displacement in words, relative to the current instruction.
    word, = unpack_from("<I", artifact, 4 * (pc - reader.LENGTH))
    displacement = ((word & 0x7ffff) ^ 0x40000) - 0x40000
    return word >> 24, (word >> 19) & 31, pc + displacement


def callable_roots(artifact: bytes) -> None:
    # Exact compact CNTR EmbeddedCallableV1 records. Each contains byte PC,
    # frame size and two length-prefixed CS1 forests (ivm_abi/src/call).
    # Leaf tags 0, 2, 7 and 8 denote Int, Quantity, AccountId and AssetDefinitionId.
    for offset, pc, frame, args, result in (
        (13201, FEE_PC, 128, (0, 2, 0), b"\x06"),
        (14295, MOVE_PC, 80, (7, 7, 8, 2), b"\x06"),
        (15224, 6758, 224, (7, 7, 2, 2, 0, 0), b"\x05\x02"),
    ):
        inputs = b"CS1\0" + pack("<Q", len(args)) + b"".join(bytes([5, k]) for k in args)
        output = b"CS1\0" + pack("<Q", 1) + result
        row = pack("<BQBIB", 8, 4 * pc, 4, frame, len(inputs)) + inputs + bytes([len(output)]) + output
        if not artifact.startswith(bytes([len(row)]) + row, offset):
            raise ValueError(f"changed CNTR callable at word {pc}")
    for pc, target, rd in ((6866, FEE_PC, 1), (6919, MOVE_PC, 1), (6936, MOVE_PC, 1), (4288, 96, 0)):
        if jump(artifact, pc) != (0x46, rd, target):
            raise ValueError(f"unexpected direct jump at word {pc}")


def locations(budget: list[dict], mapping: list[dict], source: bytes) -> None:
    """Attach private names and source statements using this generation's sidecars."""
    for fn, pc, end, frame in (("credit_bin_fee", FEE_PC, 2438, 128),
                               ("move_asset_if_needed", MOVE_PC, 4325, 80),
                               ("swap_direction", 6758, 6971, 224)):
        rows = [r for r in budget if r["function_name"] == fn]
        if (len(rows) != 1 or rows[0]["source_path"] != SOURCE
                or (rows[0]["pc_start"], rows[0]["pc_end"], rows[0]["frame_bytes"])
                != (4 * pc, 4 * end, frame)
                or not source[rows[0]["byte_start"]:rows[0]["byte_end"]].startswith(
                    f"fn {fn}(".encode())):
            raise ValueError(f"compiler budget differs for {fn}")
    for (pc, end), statement in STATEMENTS.items():
        fn = "move_asset_if_needed" if MOVE_PC <= pc < 4325 else "swap_direction"
        rows = [r for r in mapping if r["pc_start"] < 4 * end and r["pc_end"] > 4 * pc]
        if (len(rows) != 1 or rows[0]["source_path"] != SOURCE
                or rows[0]["source_kind"] != "statement" or rows[0]["function_name"] != fn
                or (rows[0]["pc_start"], rows[0]["pc_end"]) != (4 * pc, 4 * end)
                or b" ".join(source[rows[0]["byte_start"]:rows[0]["byte_end"]].split()) != statement):
            raise ValueError(f"compiler statement map differs at word {pc}")


def sidecars(path: Path, artifact: bytes) -> tuple[list[dict], list[dict]]:
    outputs = {file.name: file for file in compiler_outputs(path)}
    record = outputs[f"{path.name}.record"]
    fields = dict(line.split("=", 1) for line in record.read_text().splitlines())
    # iroha_data_model::smart_contract::contract_code_hash and
    # kotodama_lang/src/driver.rs::output_hash cover distinct transcripts.
    code_hash = iroha_hash(b"iroha:ivm:contract-artifact:v1\0" + artifact).hex()
    if code_hash != fields["artifact_hash"]:
        raise ValueError("compiled artifact differs from its native build record")

    def load(kind: str) -> list[dict]:
        data = outputs[kind + ".json"].read_bytes()
        transcript = b"kotodama-build-output-v1\0" + kind.encode() + b"\0" + pack("<Q", len(data)) + data
        if iroha_hash(transcript).hex() != fields[kind.replace("-", "_")]:
            raise ValueError(f"stale compiler {kind} sidecar")
        document = json.loads(data)
        if (document["artifact_hash"] != code_hash or document["kind"] != kind
                or document["sidecar_version"] != 1):
            raise ValueError(f"wrong compiler {kind} generation")
        return document["entries"]

    return load("budget"), load("source-map")


def check(path: Path = reader.ARTIFACT) -> None:
    artifact = path.read_bytes()
    reader.check(artifact, reader.MODEL.read_text())
    fragments(artifact[-4 * reader.LENGTH:], MODEL.read_text(), PAYMENTS.read_text())
    literals(artifact)
    callable_roots(artifact)
    locations(*sidecars(path, artifact), (reader.ROOT / SOURCE).read_bytes())


if __name__ == "__main__":
    check()
    print("Checked 220 C10 posting and payment words, 16 literals and 3 DLMM callable signatures")
