#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Compare manifest key readers using built-in RFC 8032 fixtures only."""
from __future__ import annotations

import argparse
from pathlib import Path
import subprocess
import tempfile

from check_ed25519_derivation import VECTORS
from iroha_canonical_request_auth import ED25519_PRIVATE_MULTIHASH_RE
from secure_client_config import ConfigError, create_owned_file, read_secret_token_file, unlink_owned_file
from serve_contract_console import account_config_string


ROOT = Path(__file__).resolve().parents[1]
SEED, PUBLIC = (s.upper() for s in VECTORS[0])
SINGLE = "802620" + SEED
PAIR = "802640" + SEED + PUBLIC

# Each row gives the expected results in this order:
#   * The publisher reads the first RFC key after Rust trim and FromStr.
#   * The console accepts the stripped private key's syntax.
#   * The extra credential scanner reads one token from the exported file.
# These are individual parser checks, before any actual message signing.
CASES = (
    ("single", SINGLE, "111"),
    ("pair", PAIR, "101"),
    ("tagged-single", "ed25519:" + SINGLE, "101"),
    ("tagged-pair", "ed25519:" + PAIR, "101"),
    ("wrong-public", "802640" + SEED + VECTORS[1][1].upper(), "001"),
    ("lower-public", "802640" + SEED + PUBLIC.lower(), "001"),
    ("lower-seed", SINGLE.lower(), "011"),
    ("mixed-seed", SINGLE[:7] + SINGLE[7].lower() + SINGLE[8:], "011"),
    ("zero", "802620" + "0" * 64, "011"),
    ("wrong-tag", "802640" + SEED, "001"),
    ("marked", "0x" + SINGLE, "001"),
    ("repeated-tag", "ed25519:ed25519:" + SINGLE, "001"),
    ("bad-digit", SINGLE[:-1] + "G", "001"),
    ("short", SINGLE[:-1], "001"),
    ("long", SINGLE + "0", "001"),
    ("empty", "", "000"),
    ("spaces", " \t ", "000"),
    ("terminal-cr", SINGLE + "\r", "111"),
    ("terminal-lf", SINGLE + "\n", "110"),
    ("terminal-crlf", SINGLE + "\r\n", "110"),
    ("two-lines", SINGLE + "\n" + PAIR, "000"),
    ("inner-space", SINGLE[:6] + " " + SEED, "001"),
    ("inner-nel", SINGLE[:6] + "\u0085" + SEED, "000"),
    ("padded-pair", "\t" + PAIR + "\u00a0", "100"),
    ("padded-tag", "\u2028ed25519:" + SINGLE + "\u2029", "100"),
    ("bom", "\ufeff" + SINGLE, "001"),
    ("zero-width", SINGLE + "\u200b", "001"),
    # Rust and Python both trim Unicode White_Space.
    *((f"space-{cp:04x}", chr(cp) + SINGLE + chr(cp), "110") for cp in (
        *range(9, 14), 32, 0x85, 0xA0, 0x1680, *range(0x2000, 0x200B),
        0x2028, 0x2029, 0x202F, 0x205F, 0x3000,
    )),
    # Python also strips the four extra control separators.
    *((f"control-{cp:04x}", chr(cp) + SINGLE + chr(cp), "010") for cp in range(28, 32)),
)


def file_bytes(value: str) -> bytes:
    return (value + "\n").encode("utf-8")


def check_python() -> None:
    with tempfile.TemporaryDirectory(prefix="manifest-reader-") as directory:
        for label, value, expected in CASES:
            key = account_config_string({"account": {"private_key": value}}, "private_key")
            console = ED25519_PRIVATE_MULTIHASH_RE.fullmatch(key or "") is not None
            path = create_owned_file(file_bytes(value), family="manifest-vector", directory=directory)
            try:
                try:
                    token = read_secret_token_file(path)
                except ConfigError:
                    token = None
                if token is not None and token != value.removesuffix("\r"):
                    raise ValueError(f"unexpected token contents for {label}")
            finally:
                unlink_owned_file(path)
            if f"{int(console)}{int(token is not None)}" != expected[1:]:
                raise ValueError(f"Python manifest key decision differs for {label}")


def inputs() -> bytes:
    return b"".join(value.encode("utf-8").hex().encode("ascii") + b"\n" for _, value, _ in CASES)


def lean() -> bytes:
    return subprocess.run(
        ["lake", "env", "lean", "--run", "ManifestKeyVectors.lean"],
        cwd=ROOT / "formal", input=inputs(), stdout=subprocess.PIPE, check=True, timeout=180,
    ).stdout


# The optional executable has no argument, stdin, file or network inputs.
# Feed the same UTF-8 + LF bytes read by sorafs_cli. Emit only decision bits.
PROBE = """// SPDX-License-Identifier: Apache-2.0
use iroha_crypto::{Algorithm, PrivateKey, PublicKey};
const PUBLIC: [u8; 32] = __PUBLIC__;
const FILES: &[&[u8]] = &[__FILES__];

fn main() {
    for bytes in FILES {
        let value = std::str::from_utf8(bytes).unwrap().trim();
        let accepted = match value.parse::<PrivateKey>() {
            Ok(key) => {
                let derived = PublicKey::from_private_key(&key).unwrap();
                assert_eq!(derived.try_to_bytes().unwrap(), (Algorithm::Ed25519, PUBLIC.as_slice()));
                true
            }
            Err(_) => false,
        };
        println!("{}", u8::from(accepted));
    }
}
"""


def probe_source() -> str:
    files = ",\n".join(f"&{list(file_bytes(value))}" for _, value, _ in CASES)
    return PROBE.replace("__PUBLIC__", str(list(bytes.fromhex(PUBLIC)))).replace("__FILES__", files)


def probe(rlib: Path, rustc: str) -> bytes:
    lib = rlib.resolve(strict=True)
    with tempfile.TemporaryDirectory(prefix="manifest-vectors-") as directory:
        exe = Path(directory) / "reader"
        subprocess.run(
            [rustc, "--edition=2024", "--crate-name=manifest_vectors",
             "--extern", f"iroha_crypto={lib}", "-L", f"dependency={lib.parent}", "-", "-o", exe],
            input=probe_source(), text=True, cwd=directory, check=True, timeout=180,
        )
        return subprocess.run([exe], stdin=subprocess.DEVNULL, stdout=subprocess.PIPE,
                              cwd=directory, check=True, timeout=30).stdout


def compare(output: bytes, *, native: bool = False) -> None:
    name = "Rust" if native else "Lean"
    rows = output.splitlines(keepends=True)
    if len(rows) != len(CASES):
        raise ValueError(f"wrong {name} manifest vector count")
    for (label, _, expected), row in zip(CASES, rows, strict=True):
        verdict = expected[0] if native else " ".join(expected)
        if row != (verdict + "\n").encode("ascii"):
            raise ValueError(f"{name} manifest key decision differs for {label}")


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--iroha-crypto-rlib", type=Path, help="trusted libiroha_crypto-*.rlib in its deps directory")
    parser.add_argument("--rustc", default="rustc", help="compiler matching the supplied library")
    args = parser.parse_args()
    check_python()
    compare(lean())
    readers = "Lean and Python"
    if args.iroha_crypto_rlib:
        compare(probe(args.iroha_crypto_rlib, args.rustc), native=True)
        readers = "Lean, Python and Rust"
    print(f"{readers} passed {len(CASES)} fixed manifest key vectors")


if __name__ == "__main__":
    main()
