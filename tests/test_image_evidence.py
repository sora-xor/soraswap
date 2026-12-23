# SPDX-License-Identifier: Apache-2.0
"""Entirely synthetic offline contract image evidence."""
import base64
import binascii
from copy import deepcopy
import json
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "scripts"))
from check_call_frames import address
import image_evidence as evidence
from verify_contract_proofs import Images, source_hash


def literal(body):
    tagged = "hash:" + body
    return f"{tagged}#{binascii.crc_hqx(tagged.encode(), 0xffff):04X}"


NETWORK = literal("AB" * 32)
ABI = literal("CD" * 32)
POOL, ROUTER = "dlmm.dlmm_pool", "dlmm.dlmm_router"
CODE = {POOL: b"IVM\1", ROUTER: b"router\0\xff"}
# Valid Bech32m with V1, max u64 and a synthetic 20-byte commitment.
MAX_SPACE = 2**64 - 1
MAX_ADDRESS = "irohac1q8llllllllllllcqqqqqqqqqqqqqqqqqqqqqqqqq42auehgtf8s8x"


def reply(code, space=0):
    digest = source_hash(b"iroha:ivm:contract-artifact:v1\0" + code)
    return dict(network_id=NETWORK, artifact_id=dict(dataspace_id=space,
                code_hash=literal(digest.upper())), code_b64=base64.b64encode(code).decode())


def fixture():
    images = Images({name: dict(path="artifacts/compiled/" + name.replace(".", "/") + ".to",
                                artifact_hex=code.hex()) for name, code in CODE.items()},
                    {POOL: [], ROUTER: [POOL]})
    pool, router, other = reply(CODE[POOL]), reply(CODE[ROUTER]), reply(CODE[POOL], MAX_SPACE)
    rows = [
        dict(contract=ROUTER, contract_address=address(b"router"), **router["artifact_id"],
             abi_hash=ABI, imports={POOL: address(b"pool2")}),
        dict(contract=POOL, contract_address=address(b"pool1"), **pool["artifact_id"],
             abi_hash=ABI, imports={}),
        dict(contract=POOL, contract_address=address(b"pool2"), **pool["artifact_id"],
             abi_hash=ABI, imports={}),
        dict(contract=POOL, contract_address=MAX_ADDRESS, **other["artifact_id"],
             abi_hash=ABI, imports={}),
    ]
    return images, dict(network_id=NETWORK, instances=rows, artifacts=[other, pool, router])


class ImageEvidence(unittest.TestCase):
    def setUp(self):
        self.images, self.doc = fixture()

    def parse(self, doc=None):
        return evidence.parse(json.dumps(self.doc if doc is None else doc).encode(),
                              self.images, NETWORK)

    def reject(self, path, *values):
        for value in values:
            with self.subTest(path=path, value=value):
                changed = deepcopy(self.doc)
                target = changed
                for key in path[:-1]:
                    target = target[key]
                target[path[-1]] = value
                with self.assertRaises(ValueError):
                    self.parse(changed)

    def test_distinct_addresses_shared_reply_and_separate_dataspace(self):
        capture = self.parse()
        self.assertEqual(capture.network, bytes.fromhex("ab" * 32))
        self.assertEqual([a.code for a in capture.artifacts], [CODE[POOL], CODE[POOL], CODE[ROUTER]])
        self.assertEqual(capture.artifacts[0].space, MAX_SPACE)
        self.assertEqual(capture.artifacts[0].network, capture.network)
        self.assertEqual(capture.artifacts[0].code_hash,
                         "5458c9529a0353780b480b107aece5cde71a074f7b09c263e946f074aa1575f9")
        caller, first, second, other = capture.instances
        self.assertEqual(caller.imports, ((POOL, second.address),))
        self.assertNotEqual(first.address, second.address)
        self.assertEqual(first.code_hash, second.code_hash)
        self.assertEqual(first.abi_hash, "cd" * 32)
        self.assertEqual((other.space, other.address), (MAX_SPACE, MAX_ADDRESS))

    def test_strict_utf8_json_and_duplicate_keys_at_any_depth(self):
        text = json.dumps(self.doc)
        for key in ("network_id", "contract", "artifact_id", "code_hash", POOL):
            token = f'"{key}":'
            self.assertIn(token, text)
            duplicate = '"\\u%04x%s": null, ' % (ord(key[0]), key[1:])
            with self.subTest(key=key), self.assertRaisesRegex(ValueError, "duplicate"):
                evidence.parse(text.replace(token, duplicate + token, 1).encode(), self.images, NETWORK)
        for bad in [text, text.encode("utf-16"), b"\xef\xbb\xbf" + text.encode(),
                    text.encode() + b"{}", b"\xff", b"[]", b"null",
                    text.replace('"dataspace_id": 0', '"dataspace_id": -0').encode()]:
            with self.assertRaises(ValueError):
                evidence.parse(bad, self.images, NETWORK)

    def test_schema_requires_exact_keys_and_types(self):
        for path in ((), ("instances", 0), ("artifacts", 0), ("artifacts", 0, "artifact_id")):
            target = self.doc
            for key in path:
                target = target[key]
            for key in list(target) + ["extra"]:
                changed = deepcopy(self.doc)
                obj = changed
                for part in path:
                    obj = obj[part]
                if key in obj:
                    del obj[key]
                else:
                    obj[key] = None
                with self.subTest(path=path, key=key), self.assertRaises(ValueError):
                    self.parse(changed)
        self.reject(("instances",), {}, None, [], [None])
        self.reject(("artifacts",), {}, None, [], [None])
        self.reject(("instances", 0, "contract"), None, [], "dlmm.pool")
        self.reject(("artifacts", 0, "artifact_id"), "0|" + "ab" * 32)
        for path in (("instances", 1), ("artifacts", 1, "artifact_id")):
            self.reject((*path, "dataspace_id"), True, False, 0.0, "0", -1, 2**64, None,
                        float("inf"), float("nan"))

    def test_marked_hash_literals_network_and_abi_consistency(self):
        invalid = [None, [], "ab" * 32, literal("ab" * 32), literal("00" * 32),
                   literal("FE" * 32), NETWORK[:-4] + "0000", " " + NETWORK]
        for path in (("network_id",), ("artifacts", 0, "network_id"),
                     ("artifacts", 1, "artifact_id", "code_hash"),
                     ("instances", 0, "abi_hash"), ("instances", 0, "code_hash")):
            self.reject(path, *invalid)
        self.reject(("network_id",), ABI)
        self.reject(("artifacts", 0, "network_id"), ABI)
        self.reject(("instances", 1, "abi_hash"), NETWORK)
        for network in invalid + [ABI]:
            with self.assertRaises(ValueError):
                evidence.parse(json.dumps(self.doc).encode(), self.images, network)

    def test_bech32m_checksum_version_padding_and_embedded_dataspace(self):
        valid = address(b"pool1")
        self.reject(("instances", 1, "contract_address"),
                    None, [], valid.upper(), valid[:-1], valid + " ", valid[0:7] + "b" + valid[8:],
                    valid[:-1] + ("q" if valid[-1] != "q" else "p"), MAX_ADDRESS,
                    # Correct checksums for a version 2 payload and nonzero pad bits.
                    "irohac1qgqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqq42auehgluhfkr",
                    "irohac1qyqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqq42auehfz46xtc")
        self.reject(("instances", 1, "dataspace_id"), MAX_SPACE)
        self.doc["instances"][3].update(dataspace_id=0x0102030405060708,
            contract_address="irohac1qyqsyqcyq5rqwzqqqqqqqqqqqqqqqqqqqqqqqqqq42auehg9mwvj0")
        self.doc["artifacts"][0]["artifact_id"]["dataspace_id"] = 0x0102030405060708
        self.assertEqual(self.parse().instances[3].space, 0x0102030405060708)

    def test_exact_instance_import_and_artifact_coverage(self):
        rows, replies = self.doc["instances"], self.doc["artifacts"]
        self.reject(("instances",), rows + [rows[0]], rows[:2] + rows[3:])
        self.reject(("instances", 0, "imports"), None, {}, {POOL: None}, {POOL: []},
                    {POOL: address(b"absent")}, {POOL: rows[0]["contract_address"]},
                    {POOL: address(b"pool1"), ROUTER: address(b"router")})
        self.reject(("instances", 2, "imports"), {ROUTER: address(b"router")})
        self.reject(("artifacts",), replies + [replies[1]], replies + [reply(b"unused")],
                    replies[1:], replies[:1] + replies[2:])
        self.reject(("artifacts", 0, "artifact_id", "dataspace_id"), 0, 1)
        # Remove the sole instance AND its reply. The catalog still requires it.
        self.doc["instances"] = rows[1:]
        self.doc["artifacts"] = replies[:-1]
        with self.assertRaisesRegex(ValueError, "cover"):
            self.parse()

    def test_shared_code_cannot_substitute_another_contract_for_a_link(self):
        # Even distinct contract keys may have identical files. Check each
        # binding against its own file and the linked address against the key.
        caller, pool = self.doc["instances"][:2]
        caller["code_hash"] = pool["code_hash"]
        self.doc["artifacts"].pop()
        with self.assertRaisesRegex(ValueError, "differ from local"):
            self.parse()
        self.images.files[ROUTER]["artifact_hex"] = CODE[POOL].hex()
        self.assertEqual(len(self.parse().artifacts), 2)
        caller["imports"][POOL] = caller["contract_address"]
        with self.assertRaisesRegex(ValueError, "does not resolve"):
            self.parse()

    def test_base64_and_code_hash_cannot_replace_literal_comparison(self):
        text = self.doc["artifacts"][1]["code_b64"]
        self.assertEqual(text, "SVZNAQ==")
        self.reject(("artifacts", 1, "code_b64"), None, [], "", text.rstrip("="),
                    text + "=", text + "\n", "SVZNAR==", "SVZNÅQ==", "!!!!")
        self.doc["artifacts"][1]["code_b64"] = "SVZNAg=="
        with self.assertRaisesRegex(ValueError, "digest"):
            self.parse()
        replacement = reply(b"IVM\2")
        self.doc["artifacts"][1] = replacement
        for row in self.doc["instances"][1:3]:
            row.update(replacement["artifact_id"])
        with self.assertRaisesRegex(ValueError, "differ from local"):
            self.parse()

    def test_malformed_catalog_rejected(self):
        for deps in ([], [POOL, POOL], ["other.target"]):
            self.images.dependencies[ROUTER] = deps
            with self.assertRaises(ValueError):
                self.parse()
        self.images.dependencies[ROUTER] = [POOL]
        self.images.files[POOL]["path"] = self.images.files[ROUTER]["path"]
        with self.assertRaisesRegex(ValueError, "path"):
            self.parse()


if __name__ == "__main__":
    unittest.main()
