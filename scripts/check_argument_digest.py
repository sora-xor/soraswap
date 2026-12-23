#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Cross-check public Lean BLAKE3 and compact Norito JSON vectors offline.

By default only the Python standard library and the supplied source files
are needed. Optionally compare the locked crate's portable compression and
run a fixed public probe against explicitly supplied trusted Rust libraries.
"""
import argparse
from ast import literal_eval
from hashlib import sha256
from io import BytesIO
import json
from pathlib import Path
import re
import struct
import subprocess
import tarfile
from tempfile import TemporaryDirectory
import tomllib

from check_payment_digests import declaration, numbers

DEFAULT = Path(__file__).resolve().parents[1] / "formal" / "SoraSwap"
SIZES = (0, 1, 63, 64, 65, 1023, 1024, 1025, 2048, 2049, 4097)
OBJECTS = {
    "reserve": {"amount": "1"},
    "mixed": {"z": "3", "a": "Ω", "m": "😺"},
    "escaped": {"s": '\x1f\\"\n', "a": "é"},
    "base": {"asset": "xor#universal", "amount": str(10**28)},
}

# Independent unkeyed, 32-byte BLAKE3 reference for these short public vectors.
IV = (0x6A09E667, 0xBB67AE85, 0x3C6EF372, 0xA54FF53A,
      0x510E527F, 0x9B05688C, 0x1F83D9AB, 0x5BE0CD19)
PERM = (2, 6, 3, 10, 7, 0, 4, 13, 1, 11, 12, 5, 9, 14, 15, 8)
MASK = 0xFFFFFFFF
START, END, PARENT, ROOT = 1, 2, 4, 8


def compress(cv: tuple, block: bytes, index: int, flags: int) -> tuple:
    m = struct.unpack("<16I", block.ljust(64, b"\0"))
    v = [*cv, *IV[:4], index & MASK, index >> 32, len(block), flags]

    def ror(x, n):
        return (x >> n) | ((x << (32 - n)) & MASK)

    def mix(a, b, c, d, offset):
        for word, r, s in ((m[offset], 16, 12), (m[offset + 1], 8, 7)):
            v[a] = (v[a] + v[b] + word) & MASK
            v[d] = ror(v[d] ^ v[a], r)
            v[c] = (v[c] + v[d]) & MASK
            v[b] = ror(v[b] ^ v[c], s)

    for _ in range(7):
        for i in range(4):
            mix(i, i + 4, i + 8, i + 12, 2 * i)
        for i in range(4):
            mix(i, 4 + (i+1) % 4, 8 + (i+2) % 4, 12 + (i+3) % 4, 8 + 2*i)
        m = tuple(m[j] for j in PERM)
    return tuple(v[i] ^ v[i + 8] for i in range(8))


def digest(data: bytes) -> str:
    def pieces(raw, n):
        return [raw[i:i + n] for i in range(0, len(raw), n)] or [b""]

    def tree(chunks, first, root):
        if len(chunks) == 1:
            cv, blocks = IV, pieces(chunks[0], 64)
            for i, block in enumerate(blocks):
                flags = START if i == 0 else 0
                if i + 1 == len(blocks):
                    flags |= END | root
                cv = compress(cv, block, first, flags)
            return cv
        # The left subtree is the largest complete tree strictly smaller than this one.
        split = 1 << ((len(chunks) - 1).bit_length() - 1)
        left = tree(chunks[:split], first, 0)
        right = tree(chunks[split:], first + split, 0)
        return compress(IV, struct.pack("<16I", *left, *right), 0, PARENT | root)

    return struct.pack("<8I", *tree(pieces(data, 1024), 0, ROOT)).hex()


def check_vectors(src: str) -> list[str]:
    """Check every input, rendering, digest and kernel assertion. Return expected Rust lines."""
    if declaration(src, "pattern") != ("(n : Nat)", "(List.range n).map fun i => (i % 251).toUInt8"):
        raise ValueError("review BLAKE3 pattern")
    names = ["pattern", *OBJECTS, *(f"v{n}" for n in SIZES),
             *(f"sample{i}" for i in range(1, len(OBJECTS) + 1))]
    if sorted(re.findall(r"^(?:def|theorem)\s+(\w+)", src, re.M)) != sorted(names):
        raise ValueError("review argument vector declarations")

    def theorem(name, statement):
        header, proof = declaration(src, name, "theorem")
        if re.sub(r"\n\s*", " ", header) != ": " + statement or proof != "by decide +kernel":
            raise ValueError(f"review argument vector {name}")

    def quote(text):
        # For these fixtures Lean differs from JSON only in the control escape.
        return json.dumps(text, ensure_ascii=False).replace(r"\u001f", r"\x1f")

    lines = []
    for n in SIZES:
        value = digest(bytes(i % 251 for i in range(n)))
        theorem(f"v{n}", f'text (pattern {n}) = "{value}"')
        lines.append(f"{n} {value}")
    for i, (name, obj) in enumerate(OBJECTS.items(), 1):
        fields = ",".join(f"({quote(k)},{quote(v)})" for k, v in obj.items())
        if declaration(src, name) != (": Fields", f"[{fields}]"):
            raise ValueError(f"review argument fields {name}")
        text = json.dumps(obj, sort_keys=True, ensure_ascii=False, separators=(",", ":"))
        value = digest(text.encode("utf-8"))
        rendered = json.dumps(text, ensure_ascii=False)
        theorem(f"sample{i}", f'render {name} = {rendered} ∧ text (bytes {name}) = "{value}"')
        lines.append(f"{value} {text}")
    return lines


BLAKE3_VERSION = "1.8.7"
BLAKE3_SHA256 = "6d9e454fc11f76977dc803893aff6304ed33d6a26efae8696573bea74baa27ae"


def check_lock(iroha: Path) -> None:
    lock = tomllib.loads((iroha / "Cargo.lock").read_text(encoding="utf-8"))
    rows = [p for p in lock.get("package", []) if p.get("name") == "blake3"]
    if (len(rows) != 1 or rows[0].get("version") != BLAKE3_VERSION
            or rows[0].get("source") != "registry+https://github.com/rust-lang/crates.io-index"
            or rows[0].get("checksum") != BLAKE3_SHA256):
        raise ValueError("review locked BLAKE3 version, source and checksum")


def blake3_archive(iroha: Path, archive: Path) -> tuple[str, str]:
    check_lock(iroha)
    data = archive.read_bytes()
    if sha256(data).hexdigest() != BLAKE3_SHA256:
        raise ValueError("BLAKE3 archive checksum mismatch")
    with tarfile.open(fileobj=BytesIO(data), mode="r:gz") as tar:
        def source(file: str) -> str:
            path = f"blake3-{BLAKE3_VERSION}/src/{file}"
            hits = [m for m in tar if m.name == path]
            if len(hits) != 1 or not hits[0].isfile():
                raise ValueError(f"expected one ordinary file {path}")
            return tar.extractfile(hits[0]).read().decode("utf-8")

        return source("lib.rs"), source("portable.rs")


def check_blake3_compression(lib: str, portable: str, mix: str, block: str) -> None:
    def rust_table(name: str) -> list:
        pattern = rf"^const {name}: [^=\n]+ = &?(\[[\s0-9a-fA-FxX_,\[\]]+\]);$"
        hits = re.findall(pattern, lib, re.MULTILINE)
        if len(hits) != 1:
            raise ValueError(f"expected one literal BLAKE3 {name}")
        return literal_eval(hits[0])

    def lean(src: str, name: str) -> str:
        return "".join(declaration(src, name)[1].split())

    def grid(cells: list[str]) -> str:
        return "⟨" + ",".join("⟨" + ",".join(cells[i:i + 4]) + "⟩" for i in range(0, 16, 4)) + "⟩"

    if numbers(block, "initial") != rust_table("IV"):
        raise ValueError("review BLAKE3 initial words")
    schedule = rust_table("MSG_SCHEDULE")
    if numbers(mix, "sigma") != schedule or numbers(mix, "permutation") != schedule[1]:
        raise ValueError("review BLAKE3 message schedule and permutation")
    rust = "".join(portable.split())
    rotations = re.findall(r"\.rotate_right\((\d+)\)", rust)
    if len(rotations) != 4 or rotations != re.findall(r"\.rotateRight(\d+)", lean(mix, "mix")):
        raise ValueError("review BLAKE3 rotations")
    rounds = re.findall(r"round\(&mutstate,&block_words,(\d+)\);", rust)
    if (list(map(int, rounds)) != list(range(len(schedule))) or
            lean(block, "compress") != f"finish(rounds(beginBlockvcounterlenflags)(datablock){len(rounds)})"):
        raise ValueError("review BLAKE3 compression rounds")

    # Number the Lean column fields by the Rust word indices.
    fields = [f"v.{col}.{row}" for row in "abcd" for col in "pqrs"]
    if lean(block, "state") != "[" + ",".join(fields) + "]":
        raise ValueError("review BLAKE3 word order")
    calls = re.findall(r"g\(state,(\d+),(\d+),(\d+),(\d+),msg\[schedule\[(\d+)\]\],"
                       r"msg\[schedule\[(\d+)\]\]\);", rust)
    if len(calls) != 8 or any((int(c[4]), int(c[5])) != (2*i, 2*i + 1)
                              for i, c in enumerate(calls)):
        raise ValueError("review BLAKE3 G input pairs")
    columns = [int(j) for c in calls[:4] for j in c[:4]]
    diag = [fields[int(j)] for c in calls[4:] for j in c[:4]]
    if (columns != [i + 4*j for i in range(4) for j in range(4)]
            or lean(mix, "diagonal") != grid(diag)
            or lean(mix, "round") != "columns(halfmi8(diagonal(halfmi0v)))"):
        raise ValueError("review BLAKE3 column and diagonal lanes")

    # Match the initial state and the in-place low eight XOR outputs.
    names = {f"cv[{i}]": f"v.{letter}" for i, letter in enumerate("abcdefgh")}
    names.update({f"IV[{i}]": f"initial.{letter}" for i, letter in enumerate("abcd")})
    names.update({"counter_low(counter)": "BitVec.ofNat32counter",
                  "counter_high(counter)": "BitVec.ofNat32(counter/2^32)",
                  "block_lenasu32": "BitVec.ofNat32len", "flagsasu32": "BitVec.ofNat32flags"})
    starts = re.findall(r"letmutstate=\[(.*?)\];", rust)
    if len(starts) != 1 or set(starts[0].rstrip(",").split(",")) != set(names):
        raise ValueError("review BLAKE3 initial state")
    state = [names[token] for token in starts[0].rstrip(",").split(",")]
    if lean(block, "beginBlock") != grid([state[i] for i in columns]):
        raise ValueError("review BLAKE3 counter, length, flags and chaining input")
    ends = re.findall(r"cv\[(\d+)\]=state\[(\d+)\]\^state\[(\d+)\];", rust)
    pairs = [fields[int(i)] + "^^^" + fields[int(j)] for _, i, j in ends]
    if ([int(n) for n, _, _ in ends] != list(range(8))
            or lean(block, "finish") != "⟨" + ",".join(pairs) + "⟩"):
        raise ValueError("review BLAKE3 feed-forward")


def check_blake3_source(iroha: Path, archive: Path, mix: str, block: str) -> None:
    check_blake3_compression(*blake3_archive(iroha, archive), mix, block)


ORACLE = r'''fn main() {
    for n in [0, 1, 63, 64, 65, 1023, 1024, 1025, 2048, 2049, 4097] {
        let bytes: Vec<u8> = (0..n).map(|i| (i % 251) as u8).collect();
        println!("{n} {}", blake3::hash(&bytes).to_hex());
    }
    for json in [r##"{"amount":"1"}"##,
                 r##"{"z":"3","a":"Ω","m":"😺"}"##,
                 r##"{"s":"\u001f\\\"\n","a":"é"}"##,
                 r##"{"asset":"xor#universal","amount":"10000000000000000000000000000"}"##] {
        let value: norito::json::Value = norito::json::from_slice(json.as_bytes()).unwrap();
        let text = norito::json::to_json(&value).unwrap();
        println!("{} {}", blake3::hash(text.as_bytes()).to_hex(), text);
    }
}
'''


def probe(blake3: Path, norito: Path, rustc: str, expected: list[str]) -> None:
    blake3, norito = blake3.resolve(strict=True), norito.resolve(strict=True)
    deps = blake3.parent
    if (deps.name != "deps" or deps != norito.parent or
            not all(lib.is_file() and lib.match(f"lib{name}-*.rlib")
                    for name, lib in (("blake3", blake3), ("norito", norito)))):
        raise ValueError("supply both trusted rlibs from one Cargo deps directory")
    with TemporaryDirectory() as tmp:
        source, binary = Path(tmp) / "oracle.rs", Path(tmp) / "oracle"
        source.write_text(ORACLE, encoding="utf-8")
        subprocess.run([rustc, "--edition=2024", "-L", f"dependency={deps}",
                        "--extern", f"blake3={blake3}", "--extern", f"norito={norito}",
                        source, "-o", binary], check=True, timeout=120)
        output = subprocess.check_output([binary], cwd=tmp, timeout=30)
        if output != ("\n".join(expected) + "\n").encode("utf-8"):
            raise ValueError("Rust BLAKE3 or Norito output differs from the checked vectors")


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("iroha", type=Path, help="Iroha workspace containing Cargo.lock")
    parser.add_argument("--vectors", type=Path, default=DEFAULT, help="formal/SoraSwap directory")
    parser.add_argument("--archive", type=Path, help="explicit blake3-1.8.7.crate for source comparison")
    parser.add_argument("--blake3-rlib", type=Path, help="trusted libblake3-*.rlib in Cargo deps")
    parser.add_argument("--norito-rlib", type=Path, help="trusted libnorito-*.rlib from the same deps")
    parser.add_argument("--rustc", default="rustc", help="installed compiler matching the supplied rlibs")
    args = parser.parse_args()
    if bool(args.blake3_rlib) != bool(args.norito_rlib):
        parser.error("supply --blake3-rlib and --norito-rlib together")

    try:
        def read(name):
            return (args.vectors / f"{name}.lean").read_text(encoding="utf-8")

        lines = check_vectors(read("ArgumentVectors"))
        print(f"Checked {len(lines)} Lean BLAKE3 vectors including four compact JSON renderings.")
        if args.archive:
            check_blake3_source(args.iroha, args.archive, read("Blake3Mix"), read("Blake3Block"))
            print("Checked the locked BLAKE3 archive and portable compression layout.")
        else:
            check_lock(args.iroha)
        if args.blake3_rlib:
            probe(args.blake3_rlib, args.norito_rlib, args.rustc, lines)
            print("Verified all hashes and compact JSON bytes against supplied BLAKE3 and Norito rlibs.")
    except (OSError, ValueError, subprocess.SubprocessError) as exc:
        parser.exit(1, f"{exc}\n")


if __name__ == "__main__":
    main()
