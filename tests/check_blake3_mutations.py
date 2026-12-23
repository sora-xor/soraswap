# SPDX-License-Identifier: Apache-2.0
"""Exercise the optional BLAKE3 crate comparison with explicitly supplied files."""
import argparse
from pathlib import Path
import sys
from tempfile import TemporaryDirectory
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "scripts"))
import check_argument_digest as proof


def controls(iroha: Path, archive: Path, lean: Path) -> None:
    case = unittest.TestCase()
    mix = (lean / "Blake3Mix.lean").read_text(encoding="utf-8")
    block = (lean / "Blake3Block.lean").read_text(encoding="utf-8")
    lib, portable = proof.blake3_archive(iroha, archive)
    proof.check_blake3_source(iroha, archive, mix, block)
    with TemporaryDirectory() as area:
        directory = Path(area)
        bad = directory / "bad.crate"
        bad.write_bytes(archive.read_bytes() + b"!")
        with case.assertRaisesRegex(ValueError, "checksum mismatch"):
            proof.blake3_archive(iroha, bad)
        lock = (iroha / "Cargo.lock").read_text(encoding="utf-8")
        (directory / "Cargo.lock").write_text(lock.replace(proof.BLAKE3_SHA256, "f" * 64))
        with case.assertRaisesRegex(ValueError, "locked BLAKE3"):
            proof.blake3_archive(directory, archive)
    for source, old, new, reason in (
        (mix, "[11,15,5,0", "[15,11,5,0", "schedule"),
        (mix, "[2,6,3,10", "[6,2,3,10", "permutation"),
        (mix, "rotateRight 12", "rotateRight 13", "rotations"),
        (mix, "v.p.a,v.q.b", "v.p.a,v.r.b", "diagonal"),
        (block, "0x6a09e667", "0x6a09e666", "initial words"),
        (block, "(data block) 7", "(data block) 6", "rounds"),
        (block, "counter / 2^32", "counter / 2^31", "counter"),
        (block, "32 flags", "32 len", "flags"),
        (block, "v.p.a ^^^ v.p.c", "v.p.a ^^^ v.q.c", "feed-forward"),
    ):
        changed = source.replace(old, new, 1)
        case.assertNotEqual(source, changed)
        with case.assertRaisesRegex(ValueError, reason):
            proof.check_blake3_compression(lib, portable, changed if source is mix else mix,
                                           changed if source is block else block)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--iroha", type=Path, required=True)
    parser.add_argument("--archive", type=Path, required=True)
    parser.add_argument("--vectors", type=Path, default=proof.DEFAULT)
    args = parser.parse_args()
    controls(args.iroha, args.archive, args.vectors)
    print("Checked BLAKE3 archive, lock and compression mutations.")
