# SPDX-License-Identifier: Apache-2.0
"""Bare browser transaction fields, projected public metadata and typed hashes."""
import os
from pathlib import Path
import sys
import unittest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
import check_call_payload as proof


def fields(raw):
    """Split compact fields independently of the fixture writer."""
    offset = 0
    while offset < len(raw):
        length = shift = 0
        while True:
            octet = raw[offset]
            offset += 1
            length |= (octet & 127) << shift
            if octet < 128:
                break
            shift += 7
        if offset + length > len(raw):
            raise ValueError("truncated field")
        yield offset, raw[offset:offset + length]
        offset += length


class CallPayload(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.roots = proof.signatures((proof.DEFAULT / "AssetSignatures.lean").read_text(encoding="utf-8"))
        cls.lean = (proof.DEFAULT / "CallPayloadVectors.lean").read_text(encoding="utf-8")

    def test_inventory(self):
        proof.inventory(self.roots)
        with self.assertRaisesRegex(ValueError, "inventory"):
            proof.inventory({**self.roots, proof.CASES[1][1]: (("amount", "integer"),)})

    def test_payload_boundaries(self):
        sizes = []
        for _, root, charges in proof.CASES:
            _, data = proof.example(root, self.roots[root], charges)
            sizes.append(tuple(map(len, data)))
            payment, meta, raw, signing, txid = data
            _, record = proof.calls.arguments(self.roots[root], False)
            executable = proof.calls.encode(*proof.calls.target(root), record)[1]
            parts = list(fields(raw))
            self.assertEqual([body for _, body in parts], [
                bytes(4) + b"\x20" + proof.NETWORK, b"\x32" + bytes(7) + proof.AUTHORITY,
                proof.CREATED.to_bytes(8, "little"), executable, b"\1\x08" + proof.TTL.to_bytes(8, "little"),
                b"\0", payment, meta, b"\0",
            ])
            self.assertEqual((signing[-1] & 1, txid[-1] & 1), (1, 1))
            self.assertNotEqual(signing, txid)
            for i, (offset, _) in enumerate(parts):
                changed = bytearray(raw)
                changed[offset] ^= 1
                with self.subTest(root=root, field=i):
                    other = proof.hashes(bytes(changed))
                    self.assertNotEqual(other[0], signing)
                    self.assertNotEqual(other[1], txid)
                    self.reject(raw, bytes(changed))
        self.assertEqual(sizes, [(25, 226, 497, 32, 32), (76, 257, 768, 32, 32), (139, 388, 1016, 32, 32)])

    def test_marks_and_vectors(self):
        proof.compare(self.roots, self.lean)
        _, root, charges = proof.CASES[0]
        _, (fee, meta, _, message, txid) = proof.example(root, self.roots[root], charges)
        self.assertEqual(message.hex(), "364afd8b802d00989b2dd525143a56d0187fc1b5c07a9db5e4dafc492620fcc3")
        self.assertEqual(txid.hex(), "d8dbdd55c8b4b37d41d3dbacc7ddca8053c20cc40aaa56a316cbdfab0c0e7ef7")
        for before, after in ((fee, proof.fee(proof.GAS + 1, charges)), (meta, meta[:-1]),
                              (message, txid), (txid, message), (proof.NETWORK, bytes(32))):
            self.reject(before, after)

    def reject(self, before, after):
        literal = proof.vector(before)
        self.assertIn(literal, self.lean)
        with self.assertRaisesRegex(ValueError, "CallPayloadVectors"):
            proof.compare(self.roots, self.lean.replace(literal, proof.vector(after), 1))

    def test_metadata(self):
        for _, root, charges in proof.CASES:
            args, data = proof.example(root, self.roots[root], charges)
            meta = data[1]
            self.assertIn(b'"' + proof.calls.target(root)[1].hex().encode() + b'"', meta)
            self.assertEqual(meta[:8], (4 if args else 3).to_bytes(8, "little"))
            self.assertEqual(b"contract_payload" in meta, bool(args))
            if args == [("amount", "1")]:
                self.assertTrue(meta.endswith(b'{"amount":"1"}'))
        target = proof.calls.target(root)
        args = [("z", 'a"b'), ("a", "café")]
        actual = proof.metadata(*target, args)
        self.assertEqual(proof.metadata(*target, args[::-1]), actual)
        self.assertTrue(actual.endswith('{"a":"café","z":"a\\"b"}'.encode()))
        with self.assertRaises(ValueError):
            proof.metadata(*target, args + args)

    def test_limits(self):
        self.assertEqual(proof.fee(proof.GAS, ()).hex(), "00000000140800000000000000000a010860e3160000000000")
        self.assertEqual(proof.quantity(128, 0), b"\x06\x02\0\0\0\x80\x00\x04" + bytes(4))
        self.assertEqual(len(proof.quantity((1 << 511) - 1, 0)), 74)
        for bad in ((0, 0), (-1, 0), (1 << 511, 0), (10, 1), (1, 29), (1, -1)):
            with self.assertRaises(ValueError):
                proof.quantity(*bad)
        first, second = proof.CASES[-1][2]
        for bad in ((first, first), (second, first), ((2, *first[1:]),)):
            with self.assertRaises(ValueError):
                proof.fee(proof.GAS, bad)
        for n in (0, -1, 1 << 64, False):
            with self.assertRaises(ValueError):
                proof.u64(n)
        for network, authority in ((bytes(32), proof.AUTHORITY), (proof.NETWORK[:-1], proof.AUTHORITY),
                                   (proof.NETWORK, proof.AUTHORITY[:-1])):
            with self.assertRaises(ValueError):
                proof.payload(network, authority, proof.CREATED, b"", proof.TTL, b"", b"")


class NativeCallPayload(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        configured = os.environ.get("SORASWAP_IROHA_ROOT")
        iroha = Path(configured) if configured else next(
            (p / "iroha" for p in ROOT.parents if (p / "iroha/Cargo.toml").is_file()), None)
        if iroha is None:
            raise unittest.SkipTest("native comparisons require an Iroha workspace")
        cls.src = proof.sources(iroha)
        proof.check(cls.src)

    def test_detached_handoff(self):
        for key, old, new in (
            ("routes", '"contracts.contracts_call_post", "/v1/contracts/call"',
             '"contracts.contracts_call_post", "/v1/contracts/other"'),
            ("torii", "layered_canonical_account_post(handler_post_contract_call,",
             "layered_canonical_account_post(other,"),
            ("routing", "|| transaction_payload_b64.is_none()", "|| false"),
            ("routing", "if detached_submit && creation_time_ms.is_none()", "if false"),
            ("routing", ".with_executable(dm::Executable::ContractCall(executable))", ".with_executable(other)"),
            ("routing", "STANDARD.encode(&bytes) != encoded", "false"),
            ("routing", "usize::try_from(cursor.position()).ok() != Some(bytes.len())", "false"),
            ("routing", "norito::codec::encode_adaptive(&payload) != bytes", "false"),
            ("routing", "&payload != builder.payload()", "false"),
            ("routing", "canonical_bytes != builder.encode_payload()", "false"),
            ("routing", "dm::TransactionBuilder::from_payload(payload)", "dm::TransactionBuilder::from_payload(other)"),
            ("lib", "decode_adaptive::<Self>(&buf)", "decode_adaptive::<Self>(&buf[1..])"),
            ("signed", "<Self as norito::core::DecodeFromSlice>::decode_from_slice(bytes)?",
             "<Self as norito::core::DecodeFromSlice>::decode_from_slice(&bytes[1..])?"),
            ("construction", "            payload,\n            multisig_signatures: None,",
             "            payload: other,\n            multisig_signatures: None,"),
            ("signed", "Ok(self.build_with_witness(signature, witness))", "Ok(other)"),
            ("signed", "payload: self.payload,", "payload: other,"),
            ("routing", "PreparedContractCallRequest { response, transaction }",
             "PreparedContractCallRequest { response, transaction: None }"),
            ("torii", "submit_signed_transaction_for_ingress(app, headers, accept, transaction)",
             "submit_signed_transaction_for_ingress(app, headers, accept, other)"),
            ("torii", "if decoded.signed() != &transaction", "if false"),
            ("torii", "if accepted_tx.external() != Some(&transaction)", "if false"),
            ("accepted", "self.entrypoint.as_ref()", "other.entrypoint.as_ref()"),
            ("accepted", "TransactionEntrypoint::External(entrypoint) => Some(entrypoint)",
             "TransactionEntrypoint::External(_) => None"),
        ):
            with self.subTest(key=key, change=old):
                self.assertIn(old, self.src[key])
                with self.assertRaisesRegex(ValueError, "review payload source for handoff"):
                    proof.check({**self.src, key: self.src[key].replace(old, new)})

    def test_accepted_accessors(self):
        # The method on AdmittedEntrypoint cannot substitute for either
        # missing or ambiguous accessors on the accepted transaction.
        source = self.src["accepted"]
        tag = "impl<'tx> AcceptedTransaction<'tx> {"
        method = "    pub fn entrypoint(&self) -> &TransactionEntrypoint {"
        self.assertEqual(source.count(tag), 1)
        self.assertEqual(source.count(method), 1)
        for changed in (
            source.replace(tag, "impl<'tx> Other<'tx> {"),
            source.replace(method, method.replace("entrypoint", "other")),
            source.replace(tag, tag + "\n" + method + "\n        self.entrypoint.as_ref()\n    }"),
        ):
            with self.assertRaises(ValueError):
                proof.reviewed({**self.src, "accepted": changed})

    def test_sources(self):
        src = self.src
        for key, old, new in (
            ("browser", "BROWSER_CALL_TTL_MS = 900_000", "BROWSER_CALL_TTL_MS = 900"),
            ("browser", "digest[-1] |= 1", "digest[0] |= 1"),
            ("browser", "kind_order <= previous_kind_order", "kind_order < previous_kind_order"),
            ("signed", "Authority(AuthorityFeePayment)", "Authority(u32)"),
            ("signed", "Network(NetworkId)", "Network(u32)"),
            ("signed", "limit.kind < previous", "limit.kind > previous"),
            ("signed", "pub attachments: Option", "pub attachments: Vec"),
            ("signed", "pub nonce: Option<NonZeroU32>", "pub nonce: u32"),
            ("signed", "pub time_to_live_ms: Option<NonZeroU64>", "pub time_to_live_ms: u64"),
            ("id", "self.as_genesis_hash(), writer", "self.to_string(), writer"),
            ("crypto", "hex::encode_to_slice(self.as_ref(), &mut encoded)", "hex::encode_to_slice(&[], &mut encoded)"),
            ("core", "self.to_le_bytes()", "self.to_be_bytes()"),
            ("core", "impl_le_scalar!(u64);", "impl_le_scalar!(u32);"),
            ("core", "Some(core::mem::size_of::<Self>())", "Some(4)"),
            ("core", "impl_checked_scalar!(NonZeroU64 as u64,", "impl_checked_scalar!(NonZeroU64 as u32,"),
            ("core", "<$wire as SerializePayload>::serialize(&$to_wire, writer)", "Ok(())"),
            ("core", "impl_text_payload!(Cow<'_, str>);", "impl_text_payload!(&str);"),
            ("core", "let bytes = self.as_bytes();", "let bytes = &[];"),
            ("core", "let _ = values;\n        None", "let _ = values;\n        Some(&[])"),
            ("core", "count.accept()?;", "count.finish()?;"),
            ("core", "write_entry_count(writer, len)?;", "write_entry_count(writer, 0)?;"),
            ("asset", "Self::parse_address_literal(value)", 'Self::parse_address_literal("")'),
            ("num", "payload[0] = 4 + width", "payload[0] = 8 + width"),
            ("num", "self.scale().to_le_bytes()", "self.scale().to_be_bytes()"),
            ("num", "fraction.ends_with('0')", "false"),
            ("num", "MAX_QUANTITY_MANTISSA_DECIMAL_DIGITS: usize = 154", "MAX_QUANTITY_MANTISSA_DECIMAL_DIGITS: usize = 155"),
            ("num", "pub(super) scale: u32", "pub(super) scale: u64"),
            ("meta", "self.0.insert(key, value.into())", "None"),
            ("meta", "ncore::write_len_prefixed(writer, self.1)", "Ok(())"),
            ("meta", "BTreeMap<Name, Json>", "Vec<(Name, Json)>"),
            ("json", "JsonWireRef(Cow::Borrowed(self.0.as_str()))", 'JsonWireRef(Cow::Borrowed(""))'),
            ("json", "Self::serialize_canonical_value(v)?", "String::new()"),
            ("json", "json::to_json_bounded(value, MAX_JSON_BYTES)", "json::to_json_bounded(value, 5)"),
            ("conststr", "Ord::cmp(&**self, &**other)", "Ord::cmp(&**other, &**self)"),
        ):
            with self.subTest(key=key, change=old):
                self.assertIn(old, src[key])
                with self.assertRaises(ValueError):
                    proof.check({**src, key: src[key].replace(old, new)})


if __name__ == "__main__":
    unittest.main()
