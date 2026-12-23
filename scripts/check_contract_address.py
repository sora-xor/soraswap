#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Compare the Lean C10 example with public Rust addresses and independent account bytes.

The Lean kernel checks Bech32m encoding, decoding and the example theorems.
This offline check binds their fixtures to the Iroha checkout without running
any deployment, reading operator files or calling a signer.
"""
import argparse
from hashlib import blake2b
import json
from pathlib import Path
import re

from check_argument_digest import digest
from check_payment_digests import declaration, numbers

DEFAULT = Path(__file__).resolve().parents[1] / "formal" / "NativeC10AddressExample.lean"
HOOKS = DEFAULT.with_name("NativeC10HookExample.lean")


def one(text: str, pattern: str, label: str) -> str:
    results = re.findall(pattern, text, re.MULTILINE)
    if len(results) != 1:
        raise ValueError(f"expected one public {label}")
    return results[0]


def subject(literal: str) -> bytes:
    domain = b"iroha:contract-subject:v1"
    raw = literal.encode("ascii")
    framed = (b"\x14" + len(domain).to_bytes(8, "big") + domain + (1).to_bytes(8, "big")
              + len(raw).to_bytes(8, "big") + raw)
    return b"\x14\0" + blake2b(framed, digest_size=48, person=b"iroha:acct:id:v1").digest()


def compare(lean: str, samples: str, rust: str, rows: list[dict]) -> None:
    # Capture only the published Ed25519 public key and the network digest.
    public = bytes.fromhex(one(samples, r'^    ALICE_ID,\s+"wonderland",\s+ALICE_KEYPAIR,\s+'
                                       r'"ed0120([0-9A-F]{64})",', "ALICE public key"))
    network = bytes.fromhex(one(rust, r'^    fn cross_sdk_network_id\(\) -> NetworkId \{\s+'
                                      r'"hash:([0-9A-F]{64})#A2F0"', "SDK network"))
    sdk = one(rust, r'^        let address = ContractAddress::derive\(\s+&cross_sdk_network_id\(\),'
                    r'\s+&authority,\s+7,\s+DataSpaceId::UNIVERSAL,\s+\)\s+'
                    r'\.expect\("[^"]+"\);\s+assert_eq!\(\s+address\.as_str\(\),\s+"(irohac1[a-z0-9]{53})"',
              "SDK address")
    literal = one(rust, r'^    fn contract_address_subject_is_the_protocol_account_of_the_literal\(\) \{'
                        r'\s+let address: ContractAddress =\s+"(irohac1[a-z0-9]{53})"', "subject address")
    deployer = b"\4\1" + blake2b(b"\4\0\1\x20" + public, digest_size=48, person=b"iroha:acct:id:v1").digest()

    def check_bytes(name: str, expected: bytes) -> None:
        if numbers(lean, name) != list(expected):
            raise ValueError(f"review contract address bytes {name}")

    def check_def(name: str, expected: str) -> None:
        if declaration(lean, name)[1] != expected:
            raise ValueError(f"review contract address example {name}")

    check_bytes("alice", public)
    check_bytes("network", network)
    check_bytes("deployer", deployer)
    check_def("literal", json.dumps(literal))
    check_bytes("literalSubject", subject(literal))
    for name, field, space, nonce in (("first", "universal", 0, 7), ("second", "spaceNine", 9, 8)):
        case = f"contract_address/root_{name}"
        hits = [row for row in rows if row["case"] == case]
        if len(hits) != 1:
            raise ValueError(f"expected one public {case} frame")
        row, = hits
        address = json.loads(row["json"])
        if (not isinstance(address, str) or not re.fullmatch("irohac1[a-z0-9]{53}", address)
                or row["actual_type_name"] != "iroha_data_model::smart_contract::model::ContractAddress"
                or row["bare_hex"] != (b"\x3c" + address.encode("ascii")).hex()
                or (name == "first" and address != sdk)):
            raise ValueError(f"review public {case} frame")
        check_def(name, f"⟨network,deployer,{space},{nonce}⟩")
        check_def(field, json.dumps(address))
        prefix = space.to_bytes(8, "big")
        frame = (b"iroha:contract-address:v1" + network + prefix + nonce.to_bytes(8, "big")
                 + len(deployer).to_bytes(4, "big") + deployer)
        check_bytes(name + "Body", b"\1" + prefix + bytes.fromhex(digest(frame))[:20])
        check_bytes(name + "Subject", subject(address))


def compare_paths(lean: str, hooks: str) -> None:
    """Check the physical pending-marker paths for the two public addresses."""
    for address_name, key_name in (("universal", "firstPath"), ("spaceNine", "secondPath")):
        address = json.loads(declaration(lean, address_name)[1])
        digest_bytes = bytearray(blake2b(address.encode("ascii"), digest_size=32).digest())
        digest_bytes[-1] |= 1
        if declaration(hooks, key_name)[1] != json.dumps("lc/" + digest_bytes.hex()):
            raise ValueError(f"review contract lifecycle path {key_name}")


def check(iroha: Path, example: Path = DEFAULT) -> None:
    model = iroha / "crates/iroha_data_model"
    fixtures = model / "tests/fixtures/manual_scalar_identity_frames.json"
    lean = example.read_text(encoding="utf-8")
    compare(lean,
            (iroha / "crates/iroha_test_samples/src/lib.rs").read_text(encoding="utf-8"),
            (model / "src/smart_contract.rs").read_text(encoding="utf-8"),
            json.loads(fixtures.read_text(encoding="utf-8"))["rows"])
    compare_paths(lean, HOOKS.read_text(encoding="utf-8"))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("iroha", type=Path)
    parser.add_argument("--example", type=Path, default=DEFAULT)
    args = parser.parse_args()
    check(args.iroha, args.example)
    print("Checked two public deployment vectors, two lifecycle paths and three 50-byte protocol subject identifiers.")
