#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Check the public Lean SHA-256 and BLAKE2b-256 constants and digest vectors.

Only reads Lean source. The Lean build separately checks that the model
computes the declared outputs and proves the general refinement theorems.
"""
from __future__ import annotations

import argparse
from ast import literal_eval
from hashlib import blake2b, sha256
from pathlib import Path
import re

DEFAULT = Path(__file__).resolve().parents[1] / "formal" / "SoraSwap"
MODULES = ("SeedHash", "BlakeMix", "BlakeBlock", "PayloadHash", "PayloadVectors", "BodyHash")

# RFC 7693 section 2.7. The order of each row matters, even if all
# sixteen indices still occur exactly once.
SIGMA = [
    [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15],
    [14, 10, 4, 8, 9, 15, 13, 6, 1, 12, 0, 2, 11, 7, 5, 3],
    [11, 8, 12, 0, 5, 2, 15, 13, 10, 14, 3, 6, 7, 1, 9, 4],
    [7, 9, 3, 1, 13, 12, 11, 14, 2, 6, 5, 10, 4, 0, 15, 8],
    [9, 0, 5, 7, 2, 4, 10, 15, 14, 1, 11, 12, 6, 8, 3, 13],
    [2, 12, 6, 10, 0, 11, 8, 3, 4, 13, 7, 5, 15, 14, 1, 9],
    [12, 5, 1, 15, 14, 13, 4, 10, 0, 7, 6, 3, 9, 2, 8, 11],
    [13, 11, 7, 14, 12, 1, 3, 9, 5, 0, 15, 4, 8, 6, 2, 10],
    [6, 15, 14, 9, 11, 3, 0, 8, 12, 2, 13, 7, 1, 4, 10, 5],
    [10, 2, 8, 4, 7, 6, 1, 5, 15, 11, 9, 14, 3, 12, 13, 0],
]


def sources(directory: Path) -> dict[str, str]:
    return {name: (directory / f"{name}.lean").read_text(encoding="utf-8") for name in MODULES}


def declaration(source: str, name: str, kind: str = "def") -> tuple[str, str]:
    """Read one top-level declaration and its indented continuation lines."""
    pattern = rf"^{kind}[ \t]+{re.escape(name)}(?=[\s:])([^\n]*(?:\n[ \t]+[^\n]*)*)"
    blocks = re.findall(pattern, source, re.MULTILINE)
    if len(blocks) != 1 or ":=" not in blocks[0]:
        raise ValueError(f"expected one {kind} {name}")
    header, _, value = blocks[0].partition(":=")
    return header.strip(), value.strip()


def numbers(source: str, name: str) -> list:
    _, value = declaration(source, name)
    value = value.replace("⟨", "[").replace("⟩", "]")
    if not re.fullmatch(r"[\s0-9a-fA-FxX_,\[\]]+", value):
        raise ValueError(f"expected literal numbers in {name}")
    try:
        result = literal_eval(value)
    except (ValueError, SyntaxError) as exc:
        raise ValueError(f"invalid numbers in {name}") from exc
    if not isinstance(result, list):
        raise ValueError(f"expected list in {name}")
    return result


def root_bits(prime: int, degree: int, width: int) -> int:
    """First width fractional bits of a root, using integer arithmetic."""
    scaled = prime << (degree * width)
    low, high = 0, prime << width
    while high - low > 1:
        mid = (high + low) // 2
        if mid ** degree <= scaled:
            low = mid
        else:
            high = mid
    return low % (1 << width)


def check_tables(src: dict[str, str]) -> None:
    primes = []
    n = 2
    while len(primes) < 64:
        if all(n % p for p in primes):
            primes.append(n)
        n += 1

    # RFC 6234 sections 5.1, 6.1 and 6.3. BLAKE2b uses the SHA-512 IV.
    for name, width in (("BodyHash", 32), ("SeedHash", 64)):
        if numbers(src[name], "initial") != [root_bits(p, 2, width) for p in primes[:8]]:
            raise ValueError(f"review {name} initial words")
    if numbers(src["BodyHash"], "constants") != [root_bits(p, 3, 32) for p in primes]:
        raise ValueError("review SHA-256 round constants")

    mix = src["BlakeMix"]
    if numbers(mix, "sigma") != SIGMA:
        raise ValueError("review BLAKE2b sigma")
    amounts = re.findall(r"\.rotateRight\s+(\d+)\b", declaration(mix, "mix")[1])
    if list(map(int, amounts)) != [32, 24, 16, 63]:
        raise ValueError("review BLAKE2b rotations")
    block = src["BlakeBlock"]
    iv = declaration(block, "iv")[1]
    fields = ",".join(f"BitVec.ofNat64x.{name}" for name in "abcdefgh")
    if "".join(iv.split()) != f"letx:=SeedHash.initial⟨{fields}⟩":
        raise ValueError("review BLAKE2b IV binding")
    # Unkeyed, 32-byte output, sequential mode (fanout and depth both 1).
    initial = "".join(declaration(block, "initial")[1].split())
    param = re.fullmatch(r"\{ivwitha:=iv\.a\^\^\^(0x[\da-fA-F]+|\d+)\}", initial)
    if not param or int(param[1], 0) != int.from_bytes(bytes([32, 0, 1, 1]), "little"):
        raise ValueError("review BLAKE2b-256 parameter block")


def check_vectors(src: dict[str, str]) -> None:
    # RFC 6234 SHA-256 tests 1 and 2, plus the empty input.
    two = b"abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq"
    for name, msg in (("emptyHash", b""), ("abcHash", b"abc"), ("twoHash", two)):
        if numbers(src["BodyHash"], name) != list(sha256(msg).digest()):
            raise ValueError(f"review SHA-256 {name}")

    vectors = src["PayloadVectors"]
    text = declaration(vectors, "payload")[1]
    conversion = ".toUTF8.data.toList"
    if not text.endswith(conversion):
        raise ValueError("expected UTF-8 payment input")
    try:
        literal = literal_eval(text.removesuffix(conversion))
    except (SyntaxError, ValueError) as exc:
        raise ValueError("invalid payment input literal") from exc
    if not isinstance(literal, str):
        raise ValueError("expected string payment input")
    payload = literal.encode("utf-8")
    inputs = {"empty": b"", "abc": b"abc", "payment": payload}
    inputs.update({f"n{n}": bytes(range(n)) for n in (127, 128, 129, 256)})
    for name, msg in inputs.items():
        if numbers(vectors, name) != list(blake2b(msg, digest_size=32).digest()):
            raise ValueError(f"review BLAKE2b-256 {name}")

    # Exercise both sides of the low-bit marker in the Lean kernel example.
    signing = declaration(src["PayloadHash"], "signing")[1]
    if "".join(signing.split()) != "mark(digestmsg)":
        raise ValueError("review payload marker binding")
    claim = declaration(vectors, "signing_ok", "theorem")[0]
    suffix = re.fullmatch(r":signing\[\]=empty\.take31\+\+\[(0x[\da-fA-F]+|\d+)\]"
                          r"∧signingpayload=payment", "".join(claim.split()))
    empty = numbers(vectors, "empty")
    payment = numbers(vectors, "payment")
    if (not suffix or empty[-1] % 2 != 0 or int(suffix[1], 0) != (empty[-1] | 1)
            or payment[-1] % 2 != 1):
        raise ValueError("review marked BLAKE2b-256 digest examples")


def check(src: dict[str, str]) -> None:
    check_tables(src)
    check_vectors(src)


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--vectors", type=Path, default=DEFAULT, help="SoraSwap Lean source directory")
    check(sources(parser.parse_args().vectors))
    print("Checked SHA-256 and BLAKE2b-256 tables, digest vectors and payload marker examples.")


if __name__ == "__main__":
    main()
