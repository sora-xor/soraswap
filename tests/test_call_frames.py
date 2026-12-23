# SPDX-License-Identifier: Apache-2.0
"""Bare deployed-call selection, field boundaries and source drift controls."""
import os
from pathlib import Path
import sys
import unittest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
import check_call_frames as proof


def literal(data):
    return "[" + ",".join(map(str, data)) + "]"


class CallFrames(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.roots = proof.records.signatures((proof.DEFAULT / "AssetSignatures.lean").read_text(encoding="utf-8"))
        cls.lean = (proof.DEFAULT / "CallVectors.lean").read_text(encoding="utf-8")

    def test_inventory(self):
        proof.inventory(self.roots)
        first = proof.CASES[0][1]
        last = proof.CASES[-1][1]
        for root, params in ((first, self.roots[proof.records.RESERVE]), (last, self.roots[last][::-1]),
                             (proof.records.RESERVE, ())):
            with self.subTest(root=root), self.assertRaisesRegex(ValueError, "inventory"):
                proof.inventory({**self.roots, root: params})

    def test_literal_boundaries(self):
        sizes = []
        for case, root in proof.CASES:
            addr, code, method = proof.target(root)
            _, record = proof.arguments(self.roots[root], maximum=False)
            invocation, executable = proof.encode(addr, code, method, record)
            sizes.append((len(invocation), len(executable)))
            self.assertEqual(invocation[:62], b"\x3d\x3c" + addr.encode())
            self.assertEqual(invocation[62:95], b"\x20" + code)
            self.assertEqual(invocation[94] & 1, 1)
            self.assertEqual(invocation[95:97], bytes([1 + len(method), len(method)]))
            self.assertEqual(invocation[97:97 + len(method)], method.encode())
            if record is None:
                self.assertEqual(case, "emptyCall")
                self.assertEqual(invocation[-2:], b"\1\0")
                self.assertEqual(executable[:5], b"\1\0\0\0\x74")
            else:
                self.assertEqual(invocation[-len(record) - 8:], len(record).to_bytes(8, "little") + record)
                self.assertEqual(invocation[99 + len(method)], 1)
            self.assertEqual(executable, b"\1\0\0\0" + proof.records.part(invocation))
        self.assertEqual(sizes, [(116, 121), (303, 309), (356, 362), (1617, 1623)])

    def test_option_and_length(self):
        target = proof.target(proof.CASES[0][1])
        # The bare carrier distinguishes absent from present-but-empty bytes.
        # Only an absent record is generated for a zero-argument ABI.
        self.assertNotEqual(proof.encode(*target, None), proof.encode(*target, b""))
        self.assertTrue(proof.encode(*target, b"")[0].endswith(b"\x0a\1\x08" + bytes(8)))
        for n, prefix in ((117, "7f017d"), (118, "8001017e"), (119, "8101017f"), (120, "8301018001")):
            inv, _ = proof.encode(*target, bytes(n))
            self.assertEqual(inv[114:], bytes.fromhex(prefix) + n.to_bytes(8, "little") + bytes(n))
        addr, code, method = target
        proof.encode(addr, code, "x" * 32, bytes(4659))
        for changed in ((addr[:-1], code, method, None), (addr, code[:-1], method, None),
                        (addr, bytes(32), method, None), (addr, code, "x" * 33, None),
                        (addr, code, method, bytes(4660))):
            with self.assertRaises(ValueError):
                proof.encode(*changed)

    def test_lean_fields(self):
        proof.compare(self.roots, self.lean)
        root = proof.records.RESERVE
        addr, code, method = proof.target(root)
        _, record = proof.arguments(self.roots[root], maximum=False)
        original = proof.encode(addr, code, method, record)
        other = proof.records.live(self.roots[root], {"amount": "2"})[2]
        # Replace both outputs in lockstep, varying exactly one input at a time.
        for field, changed in (
            ("address", (proof.address(b"other"), code, method, record)),
            ("code", (addr, proof.records.marked(b"other"), method, record)),
            ("method", (addr, code, "withdraw_surplus", record)),
            ("argument", (addr, code, method, other)),
            ("presence", (addr, code, method, None)),
        ):
            tampered = self.lean
            for before, after in zip(original, proof.encode(*changed), strict=True):
                self.assertIn(literal(before), tampered)
                self.assertNotEqual(before, after)
                tampered = tampered.replace(literal(before), literal(after), 1)
            with self.subTest(field=field), self.assertRaisesRegex(ValueError, "CallVectors"):
                proof.compare(self.roots, tampered)
        for old in (literal(code), addr, root, '("amount","1")', "[1,0,0,0,116", "by decide +kernel"):
            self.assertIn(old, self.lean)
            with self.subTest(old=old), self.assertRaisesRegex(ValueError, "CallVectors"):
                proof.compare(self.roots, self.lean.replace(old, "", 1))


class NativeCallFrames(unittest.TestCase):
    def test_sources(self):
        configured = os.environ.get("SORASWAP_IROHA_ROOT")
        iroha = Path(configured) if configured else next(
            (p / "iroha" for p in ROOT.parents if (p / "iroha/Cargo.toml").is_file()), None)
        if iroha is None:
            self.skipTest("native comparisons require an Iroha workspace")
        src = proof.sources(iroha)
        proof.check(src)
        for key, old, new in (
            ("client", "authority.bind_signer_key(signer)?", "Ok(())?"),
            ("client", "config.network_id, config.account.clone()", "other_network, other_account"),
            ("client", "call.code_hash_hex == code_hash", "true"),
            ("client", "Executable::ContractCall(intent.invocation)", "other"),
            ("client", "builder.payload_hash_bytes()", "builder.hash_as_entrypoint()"),
            ("call", "expected_code_hash: verified.code_hash", "expected_code_hash: verified.abi_hash"),
            ("call", "contract_address: address,", "contract_address: other,"),
            ("call", "entrypoint: entrypoint.to_owned()", "entrypoint: String::new()"),
            ("signed", "self.payload.instructions = executable", "self.payload.instructions = other"),
            ("signed", "self.payload.metadata = metadata", "self.payload.metadata = Metadata::default()"),
            ("signed", "HashOf::new(&self.payload).as_ref()", "HashOf::new(&self).as_ref()"),
            ("ordered", "if self.payload.attachments.is_some()", "if true"),
            ("deploy", "MAX_DEPLOYMENT_ARTIFACT_BYTES: usize = 16", "MAX_DEPLOYMENT_ARTIFACT_BYTES: usize = 32"),
            ("admission", "verify_contract_artifact_owned(artifact, None, profile)",
             "verify_contract_artifact_owned(artifact, None, other)"),
            ("admission", "parse_contract_metadata_for_profile(artifact, profile)?",
             "parse_contract_metadata_for_profile(artifact, other)?"),
            ("admission", "policy::ValidationProfile::Production", "policy::ValidationProfile::KotoTest"),
            ("admission", "literal::validate_literal_table(artifact, &parsed, &decoded)?;", ""),
            ("admission", "contract_code_hash(artifact)", "contract_code_hash(&[])"),
            ("smart", "iroha:ivm:contract-artifact:v1", "iroha:ivm:contract-artifact:v2"),
            ("smart", "serialize(&self.as_ref(), writer)", 'serialize(&"", writer)'),
            ("smart", "preimage.extend_from_slice(network_id.as_bytes())", "preimage.extend_from_slice(&[])"),
            ("smart", "deploy_nonce.to_be_bytes()", "deploy_nonce.to_le_bytes()"),
            ("account_address", "Ok(self.0.as_ref().to_vec())", "Ok(Vec::new())"),
            ("bech32", "0x2bc8_30a3", "0x2bc8_30a2"),
            ("crypto", "writer.write_array(&self.0)", "writer.write_array(&[])"),
            ("crypto", "norito::codec::encode_adaptive_into(value", "norito::codec::encode_dense_into(value"),
            ("transaction", "ContractCall(ContractInvocation)", "ContractCall(Vec<u8>)"),
            ("transaction", "pub arguments: Option<ContractArgumentRecord>", "pub arguments: Vec<u8>"),
            ("transaction", "Ok(Self(bytes))", "Ok(Self(vec![]))"),
            ("transaction", "serialize(&self.0, writer)", "serialize(&[], writer)"),
            ("core", "write_len_prefixed(writer, value)?", "value.serialize(writer)?"),
            ("core", ".or_else(|| value.encoded_len_hint())", ".or(Some(0))"),
            ("core", "len_prefixed_payload_len(payload_len)?.checked_add(1)", "Some(payload_len)"),
            ("encoder", "Self::for_buffer(&mut sink.buf)", "Self::for_buffer(&mut other.buf)"),
            ("encoder", "buffer.extend_from_slice(bytes);", "buffer.clear();"),
            ("lib", "encode_adaptive_into_with_flags(value, writer, core::default_encode_flags())",
             "encode_adaptive_into_with_flags(value, writer, 0)"),
        ):
            with self.subTest(key=key, change=old):
                self.assertIn(old, src[key])
                with self.assertRaises(ValueError):
                    proof.check({**src, key: src[key].replace(old, new)})


if __name__ == "__main__":
    unittest.main()
