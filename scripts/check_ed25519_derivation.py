#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Check Ed25519 key derivation and the public verification vectors.

The archive and native modes run only with explicitly supplied inputs.
No Cargo invocation, credentials, account configuration or network required.
"""
from __future__ import annotations

import argparse
from hashlib import sha256, sha512
from io import BytesIO
from pathlib import Path
import re
import subprocess
import tarfile
import tempfile
import tomllib

from check_signer_commitment import unique

ED = "ed25519-dalek"
CURVE = "curve25519-dalek"
HASH = "sha2"
REGISTRY = "registry+https://github.com/rust-lang/crates.io-index"
PIN = {
    ED: ("3.0.0", "6ebaa1a2bf1290ab3bfe5a7b771d050ebffab2711c19a81691c683a5144a25de"),
    CURVE: ("5.0.0", "b5eed333089e2e1c1ac8c6c0398e5e2497b4c9926ca6d0365ed1e099afa5bc23"),
    HASH: ("0.11.1", "47d7069beb7d6ac7b9acd1039986e73443f24234f41074da099d6f994ac9ad19"),
}
MANIFEST = {
    ED: {"version": "=3.0.0", "default-features": False, "features": ["alloc", "rand_core", "zeroize"]},
    CURVE: {"version": "5.0.0", "default-features": False},
    HASH: {"version": "0.11.1", "default-features": False, "features": ["alloc"]},
}

# RFC 8032 section 7.1, tests 1 through 3. Only these fixed pairs are used.
VECTORS = (
    ("9d61b19deffd5a60ba844af492ec2cc44449c5697b326919703bac031cae7f60",
     "d75a980182b10ab7d54bfed3c964073a0ee172f3daa62325af021a68f707511a"),
    ("4ccd089b28ff96da9db6c346ec114e0f5b8a319f35aba624da8cf6ed4fb8a6fb",
     "3d4017c3e843895a92b70aa74d1b7ebc9c982ccf2ec4968cc0cd55f12af4660c"),
    ("c5aa8df43f9f837bedb7442f31dcb7b166d38535076f094b85ce3a2e0b4458f7",
     "fc51cd8e6218a1a38da47ed00230f0580816ed13ba3303ac5deb911548908025"),
)

# Same three published messages and signatures. No signing step is needed.
SIGNATURES = (
    (b"",
     "e5564300c360ac729086e2cc806e828a84877f1eb8e5d974d873e06522490155"
     "5fb8821590a33bacc61e39701cf9b46bd25bf5f0595bbe24655141438e7a100b"),
    (b"\x72",
     "92a009a9f0d4cab8720e820b5f642540a2b27b5416503f8fb3762223ebdb69da"
     "085ac1e43e15996e458f3613d0f11d8c387b2eaeb4302aeeb00d291612bb0c00"),
    (b"\xaf\x82",
     "6291d657deec24024827e69c3abe01a30ce548a284743a445e3680d7db5ac3ac"
     "18ff9b538d16f290ae67f760984dc6594a7c15e9716ed28dc027beceea1ec40a"),
)


def check_graph(manifest: dict, workspace: dict, lock: dict) -> None:
    """Require the reviewed dependency declarations and their resolved edges."""
    if manifest["package"]["name"] != "iroha_crypto":
        raise ValueError("unexpected Iroha crypto crate")
    for name, spec in MANIFEST.items():
        if manifest["dependencies"].get(name) != spec:
            raise ValueError(f"review Iroha dependency {name}")
    for item in manifest.get("target", {}).values():
        if any(name in PIN for name in item.get("dependencies", {})):
            raise ValueError("review target-specific crypto dependency")
    for section in (manifest, *manifest.get("target", {}).values()):
        for name, spec in section.get("dependencies", {}).items():
            if name not in PIN and isinstance(spec, dict) and spec.get("package") in PIN:
                raise ValueError("review renamed crypto dependency")
    for group in workspace.get("patch", {}).values():
        for name, spec in group.items():
            if name in PIN or (isinstance(spec, dict) and spec.get("package") in PIN):
                raise ValueError("review patched Ed25519 dependency")
    if workspace.get("replace"):
        raise ValueError("review workspace replacement rules")

    def package(name: str) -> dict:
        rows = [p for p in lock["package"] if p["name"] == name and
                (name not in PIN or p["version"] == PIN[name][0])]
        if len(rows) != 1:
            raise ValueError(f"expected exactly one locked {name}")
        return rows[0]

    for name, (_, checksum) in PIN.items():
        row = package(name)
        if row.get("source") != REGISTRY or row.get("checksum") != checksum:
            raise ValueError(f"review locked source of {name}")
    if "source" in package("iroha_crypto"):
        raise ValueError("expected workspace iroha_crypto")
    for parent, children in [("iroha_crypto", [ED, CURVE, HASH]), (ED, [CURVE, HASH])]:
        for child in children:
            edges = [e for e in package(parent)["dependencies"] if e.split()[0] == child]
            target = child if child != HASH else f"{child} {PIN[child][0]}"
            ambiguous = child != HASH and sum(p["name"] == child for p in lock["package"]) != 1
            if edges != [target] or ambiguous:
                raise ValueError(f"review edge {parent} -> {child}")


def check_lock(iroha: Path) -> None:
    check_graph(*(tomllib.loads((iroha / path).read_text()) for path in
                  ("crates/iroha_crypto/Cargo.toml", "Cargo.toml", "Cargo.lock")))


def literal(source: str, name: str, kind: str) -> bytes:
    pattern = r"^def " + name + r" : " + kind + r" :=\s*"
    if kind == "List UInt8":
        pattern += r"\[[^\]]+\]"
    else:
        pattern += r"⟨\[[^\]]+\],\s*rfl⟩"
    block = unique(source, pattern + r"$")
    payload = block.split("[", 1)[1].split("]", 1)[0]
    return bytes(int(part.strip(), 0) for part in payload.split(",") if part.strip())


def check_vectors(seed_hash: str, examples: str) -> None:
    for i, (seed, public) in enumerate(VECTORS, 1):
        first = i == 1
        private = literal(seed_hash if first else examples, "vector" if first else f"test{i}",
                          r"(?:SigningBoundary\.)?Seed")
        claimed = literal(examples, f"public{i}", r"(?:SigningBoundary\.)?Seed")
        if private.hex() != seed or claimed.hex() != public:
            raise ValueError(f"review RFC 8032 vector {i}")
    if literal(seed_hash, "expected", "List UInt8") != sha512(bytes.fromhex(VECTORS[0][0])).digest():
        raise ValueError("review SHA-512 digest for RFC 8032 test 1")


def check_signatures(examples: str, message_hash: str) -> None:
    for i, (_, signature) in enumerate(SIGNATURES, 1):
        if literal(examples, f"signature{i}", "List UInt8").hex() != signature:
            raise ValueError(f"review RFC 8032 signature {i}")
    message, signature = SIGNATURES[0]
    challenge = bytes.fromhex(signature[:64] + VECTORS[0][1]) + message
    if literal(message_hash, "challenge1", "List UInt8") != challenge:
        raise ValueError("review RFC 8032 challenge input")
    if literal(message_hash, "hashed1", "List UInt8") != sha512(challenge).digest():
        raise ValueError("review RFC 8032 challenge digest")


# The checksum covers the entire archive. These landmarks describe the
# reviewed path from 32 seed bytes through compression of the public point.
LANDMARKS = {
    ED: {
        "constants.rs": ("const SECRET_KEY_LENGTH: usize = 32;",),
        "signing.rs": ("pub type SecretKey = [u8; SECRET_KEY_LENGTH];",
                       "VerifyingKey::from(&ExpandedSecretKey::from(secret_key))",
                       "Sha512::default().chain_update(secret_key).finalize()",
                       "ExpandedSecretKey::from_bytes(hash.as_ref())"),
        "hazmat.rs": ("scalar_bytes.copy_from_slice(&bytes[00..32])",
                      "Scalar::from_bytes_mod_order(clamp_integer(scalar_bytes))"),
        "verifying.rs": ("EdwardsPoint::mul_base(&expanded_secret_key.scalar)",
                         "compressed: point.compress()", "&(self.compressed).0"),
    },
    CURVE: {
        "scalar.rs": ("bytes[0] &= 0b1111_1000", "bytes[31] &= 0b0111_1111",
                      "bytes[31] |= 0b0100_0000", "let s = s_unreduced.reduce()",
                      "UnpackedScalar::montgomery_reduce(&xR)"),
        "edwards.rs": ("scalar * constants::ED25519_BASEPOINT_POINT",
                       "scalar * constants::ED25519_BASEPOINT_TABLE",
                       "self.to_affine().compress()", "let recip = self.Z.invert()"),
        "edwards/affine.rs": ("let mut s = self.y.to_bytes()",
                              "s[31] ^= self.x.is_negative().unwrap_u8() << 7"),
        "field.rs": ("(bytes[0] & 1).into()",),
        "constants.rs": ("const BASEPOINT_ORDER:", "const ED25519_BASEPOINT_COMPRESSED:"),
    },
    HASH: {
        "lib.rs": ("Sha512(CtOutWrapper<block_api::Sha512VarCore, U64>)",),
        "block_api.rs": ("type BlockSize = U128", "64 => consts::H512_512",
                         "buffer.len128_padding_be(bit_len, |b| compress512",
                         "*chunk = val.to_be_bytes()"),
        "consts.rs": ("const K64:", "const H512_512:"),
    },
}


def archive_sources(directory: Path, name: str) -> dict[str, str]:
    version, checksum = PIN[name]
    stem = f"{name}-{version}"
    data = (directory / f"{stem}.crate").read_bytes()
    if sha256(data).hexdigest() != checksum:
        raise ValueError(f"review {name} archive checksum")
    with tarfile.open(fileobj=BytesIO(data), mode="r:gz") as archive:
        return {path: archive.extractfile(f"{stem}/src/{path}").read().decode()
                for path in LANDMARKS[name]}


def numbers(source: str, pattern: str) -> list[int]:
    return [int(x, 16) for x in re.findall(r"0x[0-9a-fA-F]+", unique(source, pattern))]


def check_archives(directory: Path, seed_hash: str) -> None:
    sources = {n: archive_sources(directory, n) for n in PIN}
    for name, files in LANDMARKS.items():
        for path, anchors in files.items():
            if not all(item in sources[name][path] for item in anchors):
                raise ValueError(f"review derivation in {name}/{path}")
    consts = sources[HASH]["consts.rs"]
    for rust, lean, count in [("K64", "constants", 80), ("H512_512", "initial", 8)]:
        reference = numbers(consts, rf"^pub\(crate\) const {rust}:.*?\n\];")
        model = numbers(seed_hash, rf"^def {lean} : [^\n]+(?:\n [^\n]*)*")
        if len(reference) != count or model != reference:
            raise ValueError(f"review SHA-512 {rust} against SeedHash")
    curve = sources[CURVE]["constants.rs"]
    base = bytes(numbers(curve, r"^pub const ED25519_BASEPOINT_COMPRESSED:.*?\n\]\);"))
    order = bytes(numbers(curve, r"^pub\(crate\) const BASEPOINT_ORDER:.*?\n};"))
    if base != bytes.fromhex("58" + "66" * 31) or int.from_bytes(order, "little") != (
            2**252 + 27742317777372353535851937790883648493):
        raise ValueError("review Ed25519 basepoint or subgroup order")


# Directly link an explicitly supplied, trusted iroha_crypto library.
# The probe has no arguments, configuration files, RNG or network inputs.
PROBE = """// SPDX-License-Identifier: Apache-2.0
// RFC 8032, section 7.1, tests 1 through 3. No external data.
use iroha_crypto::{Algorithm, KeyPair, PrivateKey, PublicKey, Signature};
const VECTORS: [(&str, &str, &[u8], &str); 3] = [__VECTORS__];

fn bytes(hex: &str) -> [u8; 32] {
    assert_eq!(hex.len(), 64);
    std::array::from_fn(|i| u8::from_str_radix(&hex[2*i..2*i+2], 16).unwrap())
}

fn main() {
    let alg = Algorithm::Ed25519;
    for (i, &(seed, expected, message, signed)) in VECTORS.iter().enumerate() {
        let raw = bytes(seed);
        let expected = bytes(expected);
        let sk = PrivateKey::from_bytes(alg, &raw).unwrap();
        let derived = PublicKey::from_private_key(&sk).unwrap();
        assert_eq!(derived.try_to_bytes().unwrap(), (alg, expected.as_slice()));
        let configured = PublicKey::from_bytes(alg, &expected).unwrap();
        assert!(KeyPair::new(configured.clone(), sk).is_ok());
        let serialized = format!("802620{}", seed.to_ascii_uppercase());
        let parsed = serialized.parse::<PrivateKey>().unwrap();
        assert!(KeyPair::new(configured, parsed).is_ok());
        let (_, other_public, other_message, _) = VECTORS[(i + 1) % VECTORS.len()];
        let distinct = bytes(other_public);
        let other = PublicKey::from_bytes(alg, &distinct).unwrap();
        let signature = Signature::try_from_hex(signed).unwrap();
        signature.verify(&derived, message).unwrap();
        assert!(signature.verify(&derived, other_message).is_err());
        assert!(signature.verify(&other, message).is_err());
        assert!(KeyPair::new(other, PrivateKey::from_bytes(alg, &raw).unwrap()).is_err());
        let pair = [raw, expected].concat();
        assert!(PrivateKey::from_bytes(alg, &pair).is_ok());
        assert!(PrivateKey::from_bytes(alg, &[raw, distinct].concat()).is_err());
    }
    assert!(PrivateKey::from_bytes(alg, &[0; 32]).is_err());
}
"""


def probe_source() -> str:
    vectors = ",\n".join(
        f'("{seed}", "{public}", &{list(message)}, "{signature}")'
        for (seed, public), (message, signature) in zip(VECTORS, SIGNATURES, strict=True)
    )
    return PROBE.replace("__VECTORS__", vectors)


def probe(rlib: Path, rustc: str) -> None:
    lib = rlib.resolve(strict=True)
    with tempfile.TemporaryDirectory(prefix="ed25519-rfc-") as temp:
        target = Path(temp) / "vectors"
        subprocess.run([rustc, "--edition=2024", "--crate-name=ed25519_vectors",
                        "--extern", f"iroha_crypto={lib}", "-L", f"dependency={lib.parent}",
                        "-", "-o", target], input=probe_source(), text=True, cwd=temp, check=True)
        subprocess.run([target], cwd=temp, stdin=subprocess.DEVNULL, check=True)


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("iroha", type=Path)
    parser.add_argument("--vectors", type=Path, required=True, help="SoraSwap Lean source directory")
    parser.add_argument("--signatures", action="store_true", help="compare public signatures and challenge bytes")
    parser.add_argument("--archive-dir", type=Path, help="directory containing the three locked .crate files")
    parser.add_argument("--iroha-crypto-rlib", type=Path, help="trusted libiroha_crypto-*.rlib within its deps directory")
    parser.add_argument("--rustc", default="rustc", help="installed Rust compiler matching the supplied library")
    args = parser.parse_args()
    check_lock(args.iroha)
    seed_hash = (args.vectors / "SeedHash.lean").read_text()
    check_vectors(seed_hash, (args.vectors / "EdVectors.lean").read_text())
    print("Checked Iroha Ed25519 dependencies and three RFC 8032 vector pairs against Lean.")
    if args.signatures:
        check_signatures((args.vectors / "EdVerifyVectors.lean").read_text(),
                         (args.vectors / "MessageHash.lean").read_text())
        print("Checked three published Ed25519 signatures and the test 1 challenge against Lean.")
    if args.archive_dir:
        check_archives(args.archive_dir, seed_hash)
        print("Checked all three locked Rust archives, derivation landmarks and SHA-512 constants.")
    if args.iroha_crypto_rlib:
        probe(args.iroha_crypto_rlib, args.rustc)
        print("Iroha verified all three RFC signatures and rejected mismatched messages, keys and pairs.")


if __name__ == "__main__":
    main()
