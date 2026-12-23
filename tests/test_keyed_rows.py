# SPDX-License-Identifier: Apache-2.0
"""Offline drift tests for authenticated State rows and their certified cut."""
import hashlib
import os
from pathlib import Path
import re
import subprocess
import sys
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
import check_keyed_rows as proof


class StatementFixture(unittest.TestCase):
    """Check the public ticket and export signatures with a second implementation."""

    def test_reader_signature(self):
        root = ROOT / "formal/SoraSwap"
        ticket = (root / "PurposeTickets.lean").read_text(encoding="utf-8")
        events = proof.event_fixtures((root / "EventVectors.lean").read_text(encoding="utf-8"))
        purposes = proof.purpose_fixtures((root / "PurposeVectors.lean").read_text(encoding="utf-8"))
        vectors = dict(row.split("=", 1) for row in events + purposes)
        definition = bytes.fromhex(vectors["scope.id"])
        wallet = bytes.fromhex(vectors["purpose.atomic.0.source"])
        public = re.search(r'EventVectors.raw "([0-9a-f]{64})"', ticket)[1]
        signature = re.search(r'def signature := "([A-Za-z0-9+/=]+)"', ticket)[1]
        fixture = ticket.split("def signedBytes", 1)[1].split("theorem encoding", 1)[0]
        original = bytes.fromhex("".join(re.findall(r'"([0-9a-f]+)"', fixture)))

        def number(value):
            return bytes([value]) if value < 128 else bytes([128 | value % 128]) + number(value // 128)

        def word(octet):
            return bytes([octet]) * 32

        def challenge(result):
            snapshot = (b"soraswap:wallet-statement:quantity-effects:v1\0" +
                        word(5) + word(7) + word(result) + number(258) + number(1) +
                        number(len(definition)) + definition + wallet)
            marked = bytearray(hashlib.blake2b(snapshot, digest_size=32).digest())
            marked[-1] |= 1
            return (b"soraswap:wallet-statement:reader:v1\0" +
                    number(32) + word(51) + number(369) + word(1) + word(2) + word(3) + word(4) +
                    number(100) + number(200) + number(513) + number(7) + number(5) +
                    bytes.fromhex(public) + marked)

        self.assertEqual(original, challenge(9))
        self.check_signature(public, signature, original, challenge(11))

    def test_aggregate_audience(self):
        # Public RFC 8032 test 1 key used by both Lean statement fixtures.
        public = "d75a980182b10ab7d54bfed3c964073a0ee172f3daa62325af021a68f707511a"
        sample = (ROOT / "formal/NativeBranchAccessExample.lean").read_text(encoding="utf-8")
        signature = re.search(r'def signature := "([A-Za-z0-9+/=]+)"', sample)[1]
        original = (ROOT / "formal/SoraSwap/StatementAuthorityExamples.lean").read_text(encoding="utf-8")
        detail = re.search(r'def signature : String :=\s*"([A-Za-z0-9+/=]+)"', original)[1]

        def word(octet):
            return bytes([octet]) * 32

        def challenge(audience, scope=0, snapshot=5):
            return (b"soraswap:wallet-statement:reader:v1\0" + bytes([32]) + word(51) +
                    bytes([241, 2]) + word(1) + word(audience) + word(3) + word(4) +
                    bytes([100, 200, 1, 0, 7, scope]) + bytes.fromhex(public) + word(snapshot))

        self.check_signature(public, detail, challenge(2), challenge(8))
        self.check_signature(public, signature, challenge(8), challenge(2),
                             challenge(8, scope=1), challenge(8, snapshot=6))

    def test_export_signature(self):
        sample = (ROOT / "formal/SoraSwap/ExportSample.lean").read_text(encoding="utf-8")
        public = re.search(r'def publicKey : SigningBoundary\.Seed :=\s*⟨raw "([0-9a-f]{64})"', sample)[1]
        signature = re.search(r'def signature := "([A-Za-z0-9+/=]+)"', sample)[1]
        wire = bytes.fromhex(proof.export_fixture(sample).split("=", 1)[1])
        self.check_signature(public, signature, wire, wire[1:], wire[:-1], wire + b"\0",
                             wire[:-1] + bytes([wire[-1] ^ 1]))

    def check_signature(self, public, signature, original, *changed):
        verify = """
            const { createPublicKey, verify } = require("node:crypto");
            const [pk, signature, ...messages] = process.argv.slice(1);
            const key = createPublicKey({
                key: {kty: "OKP", crv: "Ed25519", x: Buffer.from(pk, "hex").toString("base64url")},
                format: "jwk"
            });
            for (const message of messages) {
                console.log(verify(null, Buffer.from(message, "hex"), key, Buffer.from(signature, "base64")));
            }
        """
        result = subprocess.run(["node", "-e", verify, public, signature, original.hex(), *(m.hex() for m in changed)],
                                check=True, capture_output=True, text=True)
        self.assertEqual(result.stdout.splitlines(), ["true"] + ["false"] * len(changed))


class EmissionProgram(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.rust = proof.check_emission.SOURCE.read_text(encoding="utf-8")
        cls.lean = proof.check_emission.MODEL.read_text(encoding="utf-8")

    def test_exact_input(self):
        self.assertEqual(proof.check_emission.extract(self.rust), self.lean)
        with self.assertRaisesRegex(ValueError, "differ from the Lean program"):
            proof.check_emission.check(self.rust, self.lean.replace("index x.ordinal", "size x.ordinal"))

    def test_emitted_fields(self):
        # Check field order and substitutions independently of the source digest.
        for original, replacement in (
            ("review:v1", "review:v2"),
            ("w.bytes(self.parent)?;", "w.bytes(self.result)?;"),
            ("w.byte(1)?;", "w.byte(0)?;"),
            ("w.size(count)?;", ""),
            ("w.size(i)?;", ""),
            ("w.bytes(tx.payload)?;", "w.bytes(tx.signature)?;"),
            ("w.cells(self.opening_assets)?;", "w.cells(self.closing_assets)?;"),
            ("self.history.closing.definitions", "self.history.opening.definitions"),
            ("self.history.closing.incarnations", "self.history.opening.incarnations"),
            ("self.bytes(key)?;", "self.bytes(value)?;"),
            ("self.bytes(&leg.before)?;", "self.bytes(&leg.after)?;"),
            ("self.balance(source)?;", "self.balance(destination)?;"),
            ("self.bytes(supply_before)?;", "self.bytes(supply_after)?;"),
            ("self.byte(2)?;", "self.byte(1)?;"),
            ("self.nat(effect.ordinal.into())?;", ""),
            ("self.bytes(&effect.definition)?;", "self.bytes(&effect.incarnation)?;"),
            ("self.bytes(&effect.authority_digest)?;", "self.bytes(&effect.authorization_context)?;"),
            ("self.bytes(&statement.perm_root)?;", "self.bytes(&statement.tx_set_hash)?;"),
            ("self.bytes(&call.dataspace)?;", "self.bytes(&call.route)?;"),
            ("return self.byte(0);", "return self.byte(1);"),
            ("Consumer::PendingContract => w.byte(0)", "Consumer::PendingContract => w.byte(1)"),
            ("w.size(*host)?;", ""),
            ("self.bytes(&grant.caller)?;", "self.bytes(&grant.subject.account)?;"),
            ("self.nat(grant.revision)?;", ""),
            ("EntrypointAuthorizationV1::Anyone => self.byte(0)", "EntrypointAuthorizationV1::Anyone => self.byte(1)"),
        ):
            with self.subTest(change=original):
                self.assertIn(original, self.rust)
                source = self.rust.replace(original, replacement, 1)
                with self.assertRaisesRegex(ValueError, "differ from the Lean program"):
                    proof.check_emission.check(source, self.lean)

    def test_reject_unrecognized_control(self):
        for original, replacement in (
            ("w.bytes(self.history.execution_header.as_ref())?;", "w.bytes(self.pin.header.as_ref())?;"),
            ("self.checked.len() != count", "false"),
            ("self.history.entries.len() != count", "false"),
            ("self.deliveries.iter().enumerate()", "self.deliveries.iter().rev().enumerate()"),
            ("n.checked_add(page.originals.len())", "Some(n)"),
            ("for page in pages", "for page in pages.iter().rev()"),
            ("self.byte(1)?;", "self.unknown()?;"),
            ("self.bytes(&call.route)?;", "if false { self.bytes(&call.route)?; }"),
            ("Consumer::Unsupported => None", "Consumer::Unsupported => w.byte(0)"),
            ("RuntimeLifecycle => None", "RuntimeLifecycle => self.byte(0)"),
            ("Some(w.out)", "Some(Vec::new())"),
        ):
            with self.subTest(change=original):
                self.assertIn(original, self.rust)
                with self.assertRaises(ValueError):
                    proof.check_emission.extract(self.rust.replace(original, replacement, 1))


class KeyedRows(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        configured = os.environ.get("SORASWAP_IROHA_ROOT")
        cls.iroha = Path(configured) if configured else next(
            (p / "iroha" for p in ROOT.parents if (p / "iroha/Cargo.toml").is_file()), None)
        if cls.iroha is None:
            raise unittest.SkipTest("keyed State checks require an Iroha checkout")
        cls.src = proof.sources(cls.iroha)
        proof.check(cls.src)

    def reject(self, region, *changes):
        src = self.src[region]
        for old, new in changes:
            with self.subTest(region=region, change=old):
                self.assertIn(old, src)
                with self.assertRaisesRegex(ValueError, "keyed State rows .*" + region):
                    proof.check({**self.src, region: src.replace(old, new, 1)})

    def test_incomplete_vectors(self):
        lean = (ROOT / "formal/SoraSwap/KeyedAssetChecks.lean").read_text(encoding="utf-8")
        with self.assertRaisesRegex(ValueError, "vector mismatch"):
            proof.compare_vectors("balance.zero=04000000000400000000", lean)
        with self.assertRaisesRegex(ValueError, "incomplete Lean"):
            proof.compare_vectors("", lean.replace("04000000000400000000", "missing"))

    def test_event_vectors(self):
        lean = (ROOT / "formal/SoraSwap/EventVectors.lean").read_text(encoding="utf-8")
        rows = proof.event_fixtures(lean)
        proof.compare_events("\n".join(rows), lean)
        for bad in (rows[1:], rows[::-1], rows + [rows[0]], [rows[0] + "00", *rows[1:]]):
            with self.assertRaisesRegex(ValueError, "event vector mismatch"):
                proof.compare_events("\n".join(bad), lean)
        for old, new in (("time.root.3", "time.root.2"), ("scope.3", "missing"),
                         ('"transfer.1","', '"transfer.1","0'), ('"time.root.7","', '"time.root.7","00')):
            with self.assertRaisesRegex(ValueError, "invalid Lean"):
                proof.event_fixtures(lean.replace(old, new, 1))

    def test_effect_vectors(self):
        lean = (ROOT / "formal/SoraSwap/QuantityVectors.lean").read_text(encoding="utf-8")
        rows = proof.effect_fixtures(lean)
        self.assertEqual(len(rows), 81)
        proof.compare_effects("\n".join(rows), lean)
        for bad in (rows[1:], rows[::-1], rows + [rows[0]], [rows[0] + "00", *rows[1:]],
                    [r for r in rows if not r.startswith("d7.1.")]):
            with self.assertRaisesRegex(ValueError, "effect vector mismatch"):
                proof.compare_effects("\n".join(bad), lean)
        for old, new in (("d7.1.route", "d7.0.route"), ("d7.2.0.destination.id", "d7.2.0.source.id"),
                         ("d7.3.1.supply_after", "d7.3.0.supply_after"), ('"burn"', '"retire"'),
                         ('"d7.registration.ordinal","258"', '"d7.registration.ordinal","0258"'),
                         ('"d7.0.slot","', '"d7.0.slot","a'), ('"d7.0.route","', '"d7.0.route","0'),
                         ('"d7.registration.aid","', '"d7.registration.aid","zz'),
                         ('  ("d7.0.route"', '  ("unsupported","value"),\n  ("d7.0.route"')):
            with self.subTest(change=old):
                self.assertIn(old, lean)
                with self.assertRaisesRegex(ValueError, "invalid Lean"):
                    proof.effect_fixtures(lean.replace(old, new, 1))
        for old, new in (('"burn"', '"mint"'), ('"258"', '"259"')):
            with self.assertRaisesRegex(ValueError, "effect vector mismatch"):
                proof.compare_effects("\n".join(rows), lean.replace(old, new, 1))

    def test_authority_vector(self):
        lean = (ROOT / "formal/SoraSwap/QuantityVectors.lean").read_text(encoding="utf-8")
        field = 'def authority := EventVectors.raw "'
        subject = lean.split(field, 1)[1].split('"', 1)[0]
        row = f"authority.subject={subject}"
        proof.compare_authority(row + "\n", lean)
        for bad in ("", row + "00", row + "\n" + row, row.replace("subject", "key")):
            with self.assertRaisesRegex(ValueError, "authority vector mismatch"):
                proof.compare_authority(bad, lean)
        for bad in (lean.replace(field, "missing"), lean + "\n" + lean,
                    lean.replace(subject, "0"), lean.replace(subject, "00" + subject)):
            with self.assertRaisesRegex(ValueError, "authority vector mismatch"):
                proof.compare_authority(row, bad)

    def test_purpose_vectors(self):
        lean = (ROOT / "formal/SoraSwap/PurposeVectors.lean").read_text(encoding="utf-8")
        rows = proof.purpose_fixtures(lean)
        self.assertEqual(len(rows), 42)
        proof.compare_purposes("\n".join(rows), lean)
        for bad in (rows[1:], rows[::-1], rows + [rows[0]], [rows[0] + "00", *rows[1:]],
                    [r for r in rows if not r.startswith("purpose.atomic.1.")]):
            with self.assertRaisesRegex(ValueError, "purpose vector mismatch"):
                proof.compare_purposes("\n".join(bad), lean)
        for old, new in (("purpose.authority", "missing"),
                         ("purpose.direct.frame.4", "purpose.direct.frame.5"),
                         ("purpose.atomic.1.source", "purpose.atomic.0.source"),
                         ("purpose.independent.digest", "purpose.direct.digest"),
                         ('"purpose.mint.digest","', '"purpose.mint.digest","00'),
                         ('"purpose.burn.frame.0","', '"purpose.burn.frame.0","0'),
                         ('"purpose.direct.0.amount","', '"purpose.direct.0.amount","xx')):
            with self.subTest(change=old):
                self.assertIn(old, lean)
                with self.assertRaisesRegex(ValueError, "invalid Lean"):
                    proof.purpose_fixtures(lean.replace(old, new, 1))

    def test_grant_vectors(self):
        lean = (ROOT / "formal/SoraSwap/GrantVectors.lean").read_text(encoding="utf-8")
        rows = proof.grant_fixtures(lean)
        self.assertEqual(len(rows), 8)
        proof.compare_grants("\n".join(rows), lean)
        for bad in (rows[1:], rows[::-1], rows + [rows[0]], rows[:-1] + ["grant.digest=" + "ab" * 32]):
            with self.assertRaisesRegex(ValueError, "contract grant vector mismatch"):
                proof.compare_grants("\n".join(bad), lean)
        for field in ("network", "deployer", "space", "nonce", "address", "identifier", "account", "digest"):
            prefix = f'("grant.{field}","'
            with self.subTest(field=field):
                self.assertIn(prefix, lean)
                with self.assertRaisesRegex(ValueError, "invalid Lean"):
                    proof.grant_fixtures(lean.replace(prefix, prefix + "00", 1))
        with self.assertRaisesRegex(ValueError, "invalid Lean"):
            proof.grant_fixtures(lean.replace("grant.identifier", "grant.account", 1))

    def test_export_vector(self):
        lean = (ROOT / "formal/SoraSwap/ExportSample.lean").read_text(encoding="utf-8")
        row = proof.export_fixture(lean)
        self.assertTrue(row.startswith("export.message="))
        message = row.split("=", 1)[1]
        self.assertEqual(len(bytes.fromhex(message)), 2150)
        proof.compare_export(row + "\n", lean)
        changed = row[:-2] + ("01" if row.endswith("00") else "00")
        for bad in ("", row[:-1], changed, row.upper(), row + "\n" + row, row + "\nunexpected"):
            with self.assertRaisesRegex(ValueError, "certified asset export mismatch"):
                proof.compare_export(bad, lean)
        start = "def wire : Bytes := [\n  115,"
        self.assertIn(start, lean)
        for bad in ("", "0,", "0115,", "256,", "01x,", "115,0,"):
            with self.assertRaisesRegex(ValueError, "invalid Lean"):
                proof.export_fixture(lean.replace(start, start[:-4] + bad))
        with self.assertRaisesRegex(ValueError, "invalid Lean"):
            proof.export_fixture(lean + "\ndef wire : Bytes := [0]\n")

    def test_review_inventory(self):
        proof.check(self.src)
        for key in self.src:
            with self.subTest(missing=key):
                with self.assertRaisesRegex(ValueError, "keyed State rows .*" + key):
                    proof.check({k: v for k, v in self.src.items() if k != key})
        with self.assertRaisesRegex(ValueError, "keyed State rows .*extra"):
            proof.check({**self.src, "extra": ""})

    def test_reader_requires_authenticated_inputs(self):
        self.reject("adapter",
                    ("block.height() != pin.height", "false"),
                    ("schema.digest() != pin.schema", "false"),
                    ("block.header().hash() != pin.header", "false"),
                    ("verify_committed_transaction", "verify_transaction_execution"),
                    ("tx.signature().payload().payload()", "expected.signature"),
                    ("encode_adaptive(tx.payload())", "expected.payload"),
                    ("execution.parent_world_state_root", "execution.world_state_root"),
                    ("lower = next", "lower = &[]"),
                    ("i + 1 == pages.len()", "true"),
                    ("self.selected(&[left, right], rows)", "true"),
                    ("rows.rows[1].value.as_ref()", "rows.rows[0].value.as_ref()"))
        self.reject("signed_cut",
                    ("encode_adaptive(&self.payload)", "vec![]"),
                    ("pub parent_world_state_root:", "pub previous_root:"))

    def test_detached_primary_and_threshold_binding(self):
        self.reject("adapter",
                    ("tx.bound_authority_witness().ok()?.referenced_keys().ok()?;", ""),
                    ("tx.signature().payload().payload() != expected.signature", "false"))
        self.reject("transaction", ("transaction.verify_signature().is_ok()", "true"))
        self.reject("signature",
                    ("!witness.binds(&self.payload.authority)", "false"),
                    ("primary: &self.signature.0", "primary: &other"),
                    ("match bound.authorizing_keys()?", "match other"),
                    ("signed_message_hash(&self.payload)?", "other"),
                    ("verify_typed_signature_for_signer(signature, &signatory, &message)", "Ok(())"),
                    ("self.verify_multisig_signatures(policy, &members)", "Ok(())"),
                    ("pair[0].member >= pair[1].member", "false"),
                    ("bundle.validate_canonical()?;", ""),
                    ("&bundle.signatures[0].signature != self.primary", "false"),
                    ("verify_typed_signature_for_signer(&entry.signature, signer, &payload_hash)", "Ok(())"),
                    ("collected < u32::from(policy.threshold())", "false"))

    def test_ordered_deliveries(self):
        self.reject("adapter",
                    ("block.commitment().schedule.current.network_id != *pin.network", "false"),
                    ("committed.len() != expected.len()", "false"),
                    ("committed.iter().zip(expected)", "committed.iter().rev().zip(expected)"),
                    ("verify(record, delivery)?", "verify(record, delivery).unwrap_or(0)"),
                    ("*prev >= index", "*prev > index"),
                    ("!seen.insert(delivery.payload)", "!seen.insert(delivery.signature)"),
                    ("indices.push(index)", "indices.push(0)"),
                    ("ordered_indices(committed, expected,", "ordered_indices(&[], &[],"),
                    ("record.output().network_index()", "Some(record.output_proof().leaf_index())"))
        self.reject("transaction",
                    ("self.commitment().schedule.current.network_id == *network", "true"),
                    ("self.output.network_index()", "Some(self.output_proof.leaf_index())"))
        self.reject("output", ("ExecutionOutputRef::Network(row.input_index)",
                               "ExecutionOutputRef::Network(0)"))

    def test_complete_deliveries(self):
        self.reject("adapter",
                    ("Self::authenticate_ordered(block, schema, pin, committed, expected)?",
                     "Self::authenticate_ordered(block, schema, pin, &[], &[])?"),
                    (".transaction_input_commitment", ".transaction_output_commitment"),
                    (".transaction_output_commitment", ".transaction_input_commitment"),
                    (".map_or(0, |c| c.leaf_count().get())", ".map_or(1, |c| c.leaf_count().get())"),
                    ("record.output_proof().leaf_index()", "record.entrypoint_proof().leaf_index()"),
                    ("u64::try_from(outputs.len()) == Ok(input_count)", "true"),
                    ("input_count == output_count", "input_count <= output_count"),
                    ("inputs.len() == outputs.len()", "true"),
                    ("u32::try_from(i) == Ok(input)", "true"),
                    ("output == input", "output >= input"),
                    ("full_coverage(inputs, outputs, &indices, positions)", "true"))
        self.reject("signed_cut",
                    ("pub transaction_input_commitment:", "pub other_input:"),
                    ("pub transaction_output_commitment:", "pub other_output:"),
                    ("self.leaf_count", "NonZeroU64::MIN"),
                    ("self.leaf_index", "0"))

    def test_certified_event_projection(self):
        self.reject("adapter", ("pub mod asset_events;", ""))
        self.reject("signed_cut", ("pub event_commitment:", "pub other_events:"))
        self.reject("event_reader",
                    ("self.block.execution().event_commitment", "None"),
                    ("expected.is_none().then(Vec::new)", "Some(Vec::new())"),
                    ("!= commitment.leaf_count().get()", "> commitment.leaf_count().get()"),
                    ("events.iter().map(HashOf::new)", "events.iter().rev().map(HashOf::new)"),
                    ("&root != commitment.root()", "false"),
                    ("position: u64::try_from(i).ok()?", "position: 0"),
                    ("(None, asset(x)?)", "continue"),
                    ("(None, definition(x)?)", "continue"),
                    ("Some(encode_adaptive(&x.domain))", "None"),
                    ("asset(&x.event)?", "asset(&x.event).unwrap()"),
                    ("definition(&x.event)?", "definition(&x.event).unwrap()"),
                    ("value: encode_adaptive(x.value())", "value: vec![]"),
                    ("AssetEvent::Added(x) => Effect::Added", "AssetEvent::Added(x) => Effect::Removed"),
                    ("encode_adaptive(&x.destination)", "encode_adaptive(&x.source)"),
                    ("AssetEvent::BatchTransferOutcome(_) => return None",
                     "AssetEvent::BatchTransferOutcome(_) => Effect::Added { id: vec![], amount: vec![] }"),
                    ("definition: encode_adaptive(x)", "definition: vec![]"),
                    ("encode_adaptive(&x.total_amount)", "vec![]"),
                    ("encode_adaptive(&x.minted_amount)", "vec![]"),
                    ("encode_adaptive(&x.authority)", "vec![]"),
                    ("AssetDefinitionEvent::OwnerChanged(_) => return None",
                     "AssetDefinitionEvent::OwnerChanged(_) => Effect::DefinitionCreated { id: vec![], definition: vec![] }"))

    def test_event_tree_and_external_cut(self):
        self.reject("event_commitment",
                    ("cut.transition(&self.world.external_event_buf", "cut.transition(&[]"),
                    ("\n            .transition(&self.world.external_event_buf", "\n            .transition(&[]"),
                    ("self.project_keyed_state_transition()", "self.world_state_transition()"),
                    ("event_commitment: transition.event_commitment", "event_commitment: None"),
                    ("u64::try_from(events.len())", "Ok(1u64)"),
                    ("events.iter().map(|event|", "events.iter().rev().map(|event|"),
                    ("HashOf::new(event)", "HashOf::new(&[])"),
                    ("seen != events.len()", "false"),
                    ("left?.join_application_subtrees(right?)", "right?.join_application_subtrees(left?)"))
        self.reject("event_tree",
                    ("encode_adaptive_into(value, &mut writer)", "encode_adaptive_into(&[], &mut writer)"),
                    ("hash[Self::LENGTH - 1] |= 1", "hash[0] |= 1"),
                    ("Blake2b<U32>", "Blake2b<U64>"),
                    ("iroha:merkle:leaf:v1", "iroha:merkle:leaf:v2"),
                    ("iroha:merkle:internal:v1", "iroha:merkle:internal:v2"),
                    ("Self::leaf_hash(&leaf)", "leaf"),
                    ("Some(&left), Some(&node)", "Some(&node), Some(&left)"),
                    ("Some(&left), Some(&right)", "Some(&right), Some(&left)"),
                    ("(Some(l_hash), None) => return Some(*l_hash)", "(Some(_), None) => return None"))

    def test_event_discriminants_and_fields(self):
        self.reject("event_types",
                    ("PipelineBatch(Vec<pipeline::PipelineEventBox>),", ""),
                    ("Data(#[skip_from] super::SharedDataEvent)", "Data(data::DataEvent)"),
                    ("write_len_prefixed(encoder, self.get())", "self.get().serialize(encoder)"),
                    ("#[codec(index = 3)]", "#[codec(index = 7)]"),
                    ("Asset(asset::AssetEvent)", "Other(asset::AssetEvent)"),
                    ("AssetDefinition(asset::AssetDefinitionEvent)", "Other(asset::AssetDefinitionEvent)"),
                    ("Asset(ScopedAsset)", "Asset(AssetEvent)"),
                    ("AssetDefinition(ScopedAssetDefinition)", "AssetDefinition(AssetDefinitionEvent)"),
                    ("pub domain: DomainId,", ""),
                    ("pub event: AssetDefinitionEvent,", ""),
                    ("Deleted(AssetId),", ""),
                    ("MintabilityChanged(AssetDefinitionId),", ""),
                    ("pub destination: AssetId", "pub destination: AccountId"),
                    ("pub total_amount: Quantity", "pub total_amount: Numeric"),
                    ("pub authority: AccountId", "pub authority: AssetId"))
        self.reject("event_fields",
                    ("pub value: Quantity", "pub value: Numeric"),
                    ("write_len_prefixed(writer, scope)", "Ok(())"),
                    ("(ACCOUNT_ID_LEN as u64).to_le_bytes()", "(ACCOUNT_ID_LEN as u64).to_be_bytes()"),
                    ("&self.aid_bytes, writer", "&[0u8; 16], writer"),
                    ("&self.id.as_ref(), writer", "&[], writer"),
                    ("pub(super) dataspace: Name,", ""))

    def test_ordinary_asset_emitters(self):
        self.reject("event_capture",
                    ("self.project_data_events(&events)", "self.project_data_events(&[])"),
                    ("shared_events.iter().cloned().map(EventBox::Data)", "shared_events.iter().rev().cloned().map(EventBox::Data)"),
                    ("self.external_event_buf.truncate(external_len)", "self.external_event_buf.clear()"),
                    ("DataEvent::asset(event, domain)", "DataEvent::asset(event, None)"),
                    ("external_event_sink: &mut fields.external_event_buf", "external_event_sink: &mut fields.internal_event_buf"),
                    (".append(&mut self.external_event_buf)", ".clear()"))
        self.reject("event_transfer",
                    ("AssetEvent::Removed(AssetChanged", "AssetEvent::Added(AssetChanged"),
                    ("asset: destination.clone()", "asset: source.clone()"),
                    ("AssetEvent::Transferred(AssetTransferred", "AssetEvent::Added(AssetChanged"),
                    ("applied.destination_id,", "applied.source_id,"),
                    ("} if binding.is_empty()", "} if false"),
                    ("return Ok(call_hash);", "return Ok(iroha_crypto::Hash::new([]));"),
                    ("let direct_identity = state_transaction.direct_execution_identity()", "let direct_identity = call_hash"),
                    ("norito::encode_canonical(&legs())", "norito::encode_canonical(&Vec::<()>::new())"),
                    ("authority.as_slice(),\n                legs.as_slice(),", "legs.as_slice(),"))
        self.reject("event_supply",
                    ("stored_definition.alias = None", "stored_definition.alias = asset_definition.alias().clone()"),
                    ("AssetDefinitionEvent::Created(asset_definition)", "AssetDefinitionEvent::Created(stored_definition)"),
                    ("AssetEvent::Created(asset.clone())", "AssetEvent::Deleted(asset.id().clone())"),
                    ("AssetEvent::Created(Asset::new(", "AssetEvent::Added(Asset::new("),
                    ("total_amount: new_total", "total_amount: amount.clone()"),
                    ("if flipped {", "if false {"),
                    ("minted_amount: quantity", "minted_amount: Quantity::zero()"),
                    ("AssetEvent::Removed(AssetChanged", "AssetEvent::Added(AssetChanged"),
                    ("asset: asset_id.clone()", "asset: resolved_asset_id.clone()"))

    def test_effect_reader_requires_one_complete_block(self):
        self.reject("adapter",
                    ("pub mod effects;", ""),
                    ('Self::Incarnations => "world.axt_asset_incarnations"', 'Self::Incarnations => "world.assets"'))
        self.reject("effect_reader",
                    ("Self::authenticate_complete", "Self::authenticate_ordered"),
                    ("network_id: *pin.network", "network_id: other"),
                    ("height: pin.height", "height: pin.height + 1"),
                    ("self.block.execution().ordinary_writes_root", "archive.manifest.statement_root"),
                    ("record.entrypoint().execution_call_hash()", "record.entrypoint().hash()"),
                    ("entries.len() != calls.len()", "false"),
                    ("archive.leaves.len() != tapes.len()", "false"),
                    ("archive.manifest.coverage != FastpqSourceEffectCoverageV1::Complete", "false"),
                    ("!verify_fastpq_ordinary_source_statement_archive_v1", "verify_fastpq_ordinary_source_statement_archive_v1"),
                    ("entry.execution_kind != FastpqSourceExecutionKindV1::ExecutionCall", "false"),
                    ("!matches!(entry.route, FastpqSourceRouteV1::Lane(_))", "false"),
                    ("entry.entry_hash != call", "false"),
                    ("!unique.insert(call)", "false"),
                    ("leaf.entry_index == entry_index", "true"),
                    ("tape.context != expected", "false"),
                    ("u32::try_from(tape.effects.len()).ok()? != leaf.effect_count", "false"),
                    ("execution_effects_digest_v1(tape).ok()?.as_ref() != &leaf.effects_digest", "false"),
                    ("statements.next().is_none()", "true"))

    def test_effect_projection(self):
        self.reject("effect_reader",
                    ("key.account.clone(), key.scope", "key.account.clone(), Default::default()"),
                    ("x.source.asset != x.destination.asset", "false"),
                    ("&x.source_before, &x.source_after", "&x.source_after, &x.source_before"),
                    ("&x.destination_before, &x.destination_after", "&x.source_before, &x.source_after"),
                    ("&x.balance_before, &x.balance_after", "&x.supply_before, &x.supply_after"),
                    ("encode_adaptive(&x.supply_after)", "encode_adaptive(&x.supply_before)"),
                    ("matches!(row.kind, Kind::Mint(_))", "true"),
                    ("Kind::Retire(_) => return None", "Kind::Retire(_) => continue"),
                    ("asset.incarnation.validate().ok()?;", ""),
                    ("ordinal: row.ordinal", "ordinal: 0"),
                    ("encode_adaptive(&row.authority_digest)", "vec![]"),
                    ("encode_adaptive(&row.authorization_context)", "vec![]"),
                    ("encode_adaptive(&asset.incarnation)", "vec![]"),
                    ("encode_adaptive(amount)", "vec![]"),
                    ("slot: leaf.slot", "slot: 0"),
                    ("encode_adaptive(&entry.route)", "vec![]"),
                    ("encode_adaptive(&entry.dataspace_id)", "vec![]"))

    def test_registration_lifecycle(self):
        self.reject("incarnation",
                    ("asset-incarnation:v1", "asset-incarnation:v2"),
                    ("asset_definition_id.aid_bytes()", "owner.aid_bytes()"),
                    ("network_id.as_bytes()", "&[]"),
                    ("registration_header_hash.as_ref()", "execution_identity.as_ref()"),
                    ("execution_identity.as_ref()", "&[]"),
                    ("lifecycle_ordinal.to_be_bytes()", "lifecycle_ordinal.to_le_bytes()"),
                    ("if logical_payload_is_zero", "if false"),
                    ("bytes[Hash::LENGTH - 1] & !1 == 0", "false"),
                    ("hash.as_ref() != &bytes", "false"),
                    ("Self::try_from_bytes(*self.as_bytes())", "Ok(())"),
                    ("world.axt_asset_incarnations", "world.asset_definitions"),
                    ("LaneId(u32)", "LaneId(u64)"),
                    ("DataSpaceId(u64)", "DataSpaceId(u32)"))
        self.reject("event_supply", (".register_quantity_definition(", ".insert("))
        self.reject("effect_registration",
                    ("self._curr_block.hash()", "previous.hash()"),
                    ("self.network_id()", "other.network_id()"),
                    (".tx_call_hash", ".current_network_entrypoint_hash"),
                    ("lifecycle_transition_ordinal: 0", "lifecycle_transition_ordinal: 1"),
                    (".checked_add(1)", ".wrapping_add(1)"),
                    ("state_transaction.next_lifecycle_transition_seed()?", "(hash, 0)"),
                    ("!definition.total_quantity().is_zero()", "false"),
                    ("self.axt_asset_incarnations.get(definition_id).is_some()", "false"),
                    (".insert(definition_id, incarnation)", ".remove(&definition_id)"))

    def test_export_authentication(self):
        self.reject("adapter", ("pub mod export;", ""))
        self.reject("export_reader",
                    ("self.contract_lifecycle(pin, committed, expected, source, policy, steps, history)?", "vec![]"),
                    ("self.asset_events(events)?", "events"),
                    ("!self.tables(Table::Assets, opening_assets, closing_assets)", "false"),
                    ("self.block.execution()", "other.block.execution()"),
                    ("execution.parent_world_state_root.as_ref()", "execution.world_state_root.as_ref()"),
                    ("execution.world_state_root.as_ref()", "execution.parent_world_state_root.as_ref()"),
                    ("deliveries: expected,", "deliveries: &[],"),
                    ("checked: &checked,", "checked: &[],"),
                    (".encode(max_bytes)", ".encode(usize::MAX)"),
                    ("self.checked.len() != count", "false"),
                    ("self.history.entries.len() != count", "false"))

    def test_export_framing(self):
        self.reject("export_reader",
                    ("soraswap:certified-asset-review:v1\\0", "soraswap:certified-asset-review:v1"),
                    ("w.raw(DOMAIN)?", "w.bytes(DOMAIN)?"),
                    ("self.out.len().checked_add(block.len())? > self.limit", "false"),
                    ("self.out.try_reserve(block.len()).ok()?", "self.out.reserve(block.len())"),
                    ("while n >= 128", "while n > 128"),
                    ("0x80 | (n & 0x7f)", "n & 0x7f"),
                    ("n >>= 7", "n >>= 8"),
                    ("self.nat(u64::try_from(n).ok()?)", "self.nat(n as u64)"),
                    ("self.size(field.len())?", "self.size(0)?"),
                    ("self.size(items.len())?", "self.size(1)?"),
                    ("n.checked_add(page.originals.len())", "Some(n + 1)"),
                    ("self.size(total)?", "self.size(pages.len())?"),
                    ("for page in pages", "for page in pages.iter().rev()"),
                    ("self.bytes(key)?", "self.bytes(value)?"),
                    ("self.bytes(value)?", "self.bytes(key)?"))

    def test_export_cut_and_tables(self):
        self.reject("export_reader",
                    ("w.bytes(self.pin.network.as_bytes())?", "w.bytes(b\"\")?"),
                    ("w.nat(self.pin.height)?", "w.nat(1)?"),
                    ("w.bytes(self.pin.header.as_ref())?", "w.bytes(self.parent)?"),
                    ("w.bytes(&self.pin.schema)?", "w.bytes(self.result)?"),
                    ("w.byte(1)?; // SumeragiRootScope::Global", "w.byte(0)?;"),
                    ("w.bytes(self.parent)?", "w.bytes(self.result)?"),
                    ("w.bytes(self.result)?", "w.bytes(self.parent)?"),
                    ("w.size(count)?;\n        w.size(count)?;", "w.size(count)?;"),
                    ("w.size(i)?", "w.size(0)?"),
                    ("w.bytes(tx.payload)?", "w.bytes(tx.signature)?"),
                    ("w.bytes(tx.signature)?", "w.bytes(tx.payload)?"),
                    ("w.bytes(&encode_adaptive(event))", "w.bytes(&[])"),
                    ("w.cells(self.opening_assets)?", "w.cells(self.closing_assets)?"),
                    ("w.cells(self.history.opening.definitions)?", "w.cells(self.history.closing.definitions)?"),
                    ("w.cells(self.closing_assets)?", "w.cells(self.opening_assets)?"),
                    ("w.cells(self.history.closing.definitions)?", "w.cells(self.history.opening.definitions)?"),
                    ("w.cells(self.history.opening.incarnations)?", "w.cells(self.history.closing.incarnations)?"),
                    ("w.cells(self.history.closing.incarnations)?", "w.cells(self.history.opening.incarnations)?"))

    def test_export_quantity_effects(self):
        self.reject("export_reader",
                    ("w.call(&checked.approved.call)", "Some(())"),
                    ("self.nat(call.entry_index.into())?", "self.nat(0)?"),
                    ("self.bytes(&call.entry_hash)?", "self.bytes(&call.route)?"),
                    ("self.bytes(&call.route)?", "self.bytes(&call.dataspace)?"),
                    ("self.bytes(&call.dataspace)?", "self.bytes(&call.route)?"),
                    ("return self.byte(0);", "return self.byte(1);"),
                    ("self.nat(statement.statement_index.into())?", "self.nat(0)?"),
                    ("self.nat(statement.slot)?", "self.nat(0)?"),
                    ("self.bytes(&statement.perm_root)?", "self.bytes(&statement.tx_set_hash)?"),
                    ("self.bytes(&statement.tx_set_hash)?", "self.bytes(&statement.effects_digest)?"),
                    ("self.bytes(&statement.effects_digest)?", "self.bytes(&statement.perm_root)?"),
                    ("self.list(&statement.effects, Self::effect)", "self.size(0)"),
                    ("self.nat(effect.ordinal.into())?", "self.nat(0)?"),
                    ("self.bytes(&effect.authority_digest)?", "self.bytes(&[])?"),
                    ("self.bytes(&effect.authorization_context)?", "self.bytes(&[])?"),
                    ("self.bytes(&effect.definition)?", "self.bytes(&effect.incarnation)?"),
                    ("self.bytes(&effect.incarnation)?", "self.bytes(&effect.definition)?"),
                    ("self.bytes(&effect.amount)?", "self.bytes(&[])?"),
                    ("self.bytes(&leg.id)?", "self.bytes(&[])?"),
                    ("self.bytes(&leg.before)?", "self.bytes(&leg.after)?"),
                    ("self.bytes(&leg.after)", "self.bytes(&leg.before)"),
                    ("self.balance(source)?", "self.balance(destination)?"),
                    ("self.balance(destination)", "self.balance(source)"),
                    ("self.byte(1)?;\n                self.balance(balance)?;", "self.byte(2)?;"),
                    ("self.byte(2)?;", "self.byte(1)?;"),
                    ("self.bytes(supply_before)?", "self.bytes(supply_after)?"),
                    ("self.bytes(supply_after)", "self.bytes(supply_before)"))

    def test_export_clock_and_grants(self):
        self.reject("export_reader",
                    ("w.bytes(self.history.execution_header.as_ref())?", "w.bytes(self.pin.header.as_ref())?"),
                    ("w.list(self.history.entries, Writer::clock)?", "w.size(0)?"),
                    ("self.bytes(capture.identity.as_ref())?", "self.bytes(&[])?"),
                    ("self.list(capture.seeds,", "self.list(&[],"),
                    ("w.nat(seed.ordinal)?", "w.nat(0)?"),
                    ("Consumer::PendingContract => w.byte(0)", "Consumer::PendingContract => w.byte(1)"),
                    ("w.size(*host)?", "w.size(0)?"),
                    ("w.bytes(&encode_adaptive(definition))", "w.bytes(&[])"),
                    ("Consumer::Unsupported => None", "Consumer::Unsupported => w.byte(0)"),
                    ("w.list(&checked.approved.paths,", "w.list(&[],"),
                    ("w.list(path, Writer::frame)", "w.size(0)"),
                    ("self.bytes(grant.subject.address.as_str().as_bytes())?", "self.bytes(&[])?"),
                    ("self.bytes(&grant.subject.account)?", "self.bytes(&grant.caller)?"),
                    ("self.bytes(&grant.caller)?", "self.bytes(&grant.subject.account)?"),
                    ("self.bytes(grant.code.as_ref())?", "self.bytes(&[])?"),
                    ("self.nat(grant.revision)?", "self.nat(1)?"),
                    ("self.bytes(grant.entrypoint.as_bytes())?", "self.bytes(&[])?"),
                    ("EntrypointAuthorizationV1::Anyone => self.byte(0)", "EntrypointAuthorizationV1::Anyone => self.byte(1)"),
                    ("self.bytes(name.as_ref().as_bytes())", "self.bytes(&[])"),
                    ("EntrypointAuthorizationV1::RuntimeLifecycle => None", "EntrypointAuthorizationV1::RuntimeLifecycle => self.byte(0)"))

    def test_lifecycle_inventory(self):
        self.reject("adapter", ("pub mod lifecycle;", ""))
        self.reject("lifecycle_reader",
                    ("pin.height <= 1", "false"),
                    ("self.contract_grants(pin, committed, expected, source, review, traces)?", "vec![]"),
                    ("Table::Definitions, opening.definitions, closing.definitions", "Table::Assets, a, b"),
                    ("Table::Incarnations,", "Table::Contract,"),
                    ("opening.incarnations,", "closing.incarnations,"),
                    ("closing.incarnations,", "opening.incarnations,"),
                    ("opening.inventory()?", "Inventory::new()"),
                    ("closing.inventory()?", "opening.inventory()?"),
                    ("raw.strip_prefix(&[32])?", "raw"),
                    ("AxtAssetIncarnationV1::try_from_bytes(bytes)", "Ok(fallback)"),
                    ("encode_adaptive(&token) != raw", "false"),
                    ("tokens.insert(key, raw).is_some()", "false"),
                    ("decode_bare_with_layout(raw, WireLayout::Compact)", "decode(raw)"),
                    ("AssetDefinitionId::from_uuid_bytes(definition.id().aid_bytes())", "Ok(id)"),
                    ("encode_adaptive(&id) != key", "false"),
                    ("encode_adaptive(&definition) != raw", "false"),
                    ("tokens.remove(key)?", "tokens.get(key)?"),
                    ("tokens.is_empty().then_some(live)", "Some(live)"),
                    ("state == closing", "state.len() == closing.len()"))

    def test_lifecycle_positions(self):
        self.reject("lifecycle_reader",
                    ("entries.len() != approved.len()", "false"),
                    ("traces.len() != approved.len()", "false"),
                    ("approved.into_iter().zip(entries)", "approved.into_iter().zip(entries.iter().rev())"),
                    ("call.entry_hash != encode_adaptive(&entry.identity)", "false"),
                    ("let mut next = 0_u64", "let mut next = 1_u64"),
                    ("seed.ordinal != next", "seed.ordinal < next"),
                    ("next.checked_add(1)?", "next.wrapping_add(1)"),
                    ("Consumer::Unsupported => return None", "Consumer::Unsupported => ()"),
                    ("Consumer::PendingContract => ()", "Consumer::PendingContract => next -= 1"),
                    ("AxtAssetIncarnationV1::derive(", "fallback("),
                    ("&entry.identity,", "&payment.identity,"),
                    ("ordinal: seed.ordinal,", "ordinal: 0,"),
                    ("host != installed.host", "false"),
                    ("definition.id() != &installed.definition", "false"),
                    ("state.contains_key(&key)", "false"),
                    ("definition.mintable() != Mintable::Once", "false"),
                    ("!definition.total_quantity().is_zero()", "false"),
                    ("stored.alias = None", "stored.alias = definition.alias.clone()"),
                    ("encode_adaptive(&installed.incarnation)", "vec![]"),
                    ("records.next()?", "records.clone().next()?"),
                    ("tape.next()?", "tape.clone().next()?"),
                    ("records.next().is_some() || tape.next().is_some()", "false"))

    def test_lifecycle_payment(self):
        self.reject("lifecycle_reader",
                    ("effect.definition != encode_adaptive(definition.id())", "false"),
                    ("effect.incarnation != live.incarnation", "false"),
                    ("encode_adaptive(definition) != live.definition", "false"),
                    ("matches!(definition.mintable(), Mintable::Limited(_))", "false"),
                    ("stored.consume_mintability().ok()?", "()"),
                    ("definition.total_quantity().checked_add(q)", "Ok(q)"),
                    ("definition.total_quantity().checked_sub(q)", "Ok(q)"),
                    ("*before != encode_adaptive(definition.total_quantity())", "false"),
                    ("*after != encode_adaptive(stored.total_quantity())", "false"),
                    ("live.definition = encode_adaptive(&stored)", "()"))

    def test_lifecycle_native(self):
        self.reject("event_supply", ("stored_definition.alias = None", "()"))
        self.reject("lifecycle_state",
                    ("_curr_block: fields._curr_block,", "_curr_block: previous,"),
                    ("self._curr_block.height().get() == 1", "true"),
                    ("self.block_hashes.is_empty()", "true"),
                    ("incarnation.validate()", "Ok(())"),
                    ("declares_hajimari", "true"),
                    ("suspended_pending.or(pending_lifecycle_kind", "None.or(pending_lifecycle_kind"),
                    ("new_pending_contract_lifecycle(", "skip_seed("),
                    ("!is_uuid_v4_bytes(&aid_bytes)", "false"),
                    ("(bytes[6] >> 4) == 0b0100", "true"),
                    ("(bytes[8] & 0b1100_0000) == 0b1000_0000", "true"),
                    ("Self::from_uuid_bytes(aid_bytes)", "Ok(Self::from_uuid_bytes_unchecked(aid_bytes))"),
                    ("core::decode_canonical_value(bytes)", "decode(bytes)"),
                    ("self.mintable.consume_one()", "Ok(false)"),
                    ("*self = Self::Not", "()"),
                    ("self.try_add(other)", "self.try_sub(other)"),
                    ("result.mantissa().is_negative()", "false"))

    def test_lifecycle_seed_inventory(self):
        self.reject("seed_sites",
                    ("state.rs lifecycle_transition_ordinal 4", "state.rs lifecycle_transition_ordinal 5"),
                    ("code.rs next_lifecycle_transition_seed 1", "code.rs next_lifecycle_transition_seed 2"))
        with TemporaryDirectory() as root:
            folder = Path(root) / "nested"
            folder.mkdir()
            source = folder / "consumer.rs"
            source.write_text("tx.next_lifecycle_transition_seed()?;\n" * 2, encoding="utf-8")
            self.assertEqual(proof.seed_sites(Path(root)),
                             "nested/consumer.rs next_lifecycle_transition_seed 2")

    def test_source_entry_and_archive(self):
        self.reject("effect_identity",
                    ("transaction.tx_call_hash = Some(Hash::from(input.execution_call_hash()))", "transaction.tx_call_hash = None"),
                    ("transaction.current_lane_id != Some(route.lane_id)", "false"),
                    ("transaction.current_dataspace_id != Some(route.dataspace_id)", "false"),
                    ("transaction.hash_as_entrypoint()", "HashOf::new(self)"),
                    ("ExternalEntrypointRef(self.payload())", "self.signature()"))
        self.reject("effect_archive",
                    ("FastpqOrdinarySourceStatements = 0xD7", "FastpqOrdinarySourceStatements = 0xD8"),
                    ("archive.manifest == rebuilt", "true"),
                    ("manifest.source == expected_source", "true"),
                    ("fastpq_source_execution_entries_digest_v1(entries,", "fastpq_source_execution_entries_digest_v1(&[],"),
                    ("leaf.statement_index != u32::try_from(index).ok()?", "false"),
                    ("leaf.entry_index <= prior.entry_index", "leaf.entry_index < prior.entry_index"),
                    ("leaf.effect_count == 0", "false"),
                    ("entry.entry_hash != leaf.entry_hash", "false"),
                    ("entry.execution_kind != leaf.execution_kind", "false"),
                    ("entry.route != leaf.route", "false"),
                    ("entry.dataspace_id != leaf.dataspace_id", "false"),
                    ("siblings.len() != 256", "false"),
                    ("let bit = 255 - level", "let bit = level"),
                    ("current == expected_ordinary_writes_root", "true"),
                    ("if leaves.is_empty()", "if false"),
                    ("(!hashing_failed).then(|| StatementTree::new(root, count))", "Some(StatementTree::new(root, count))"),
                    ("1usize << (leaves.len() - 1).ilog2()", "leaves.len() / 2"),
                    ("left.join_application_subtrees(right)", "right.join_application_subtrees(left)"),
                    ("|| self.subtree(left), || self.subtree(right)", "|| self.subtree(right), || self.subtree(left)"),
                    ("Some((left_result?, right_result?))", "left_result.zip(retry)"),
                    ("(jobs.eligible() && jobs.chain == chain_discriminant()).then_some(pair)", "Some(pair)"),
                    ("&& norito::core::effective_decode_flags().is_none()", ""),
                    ("self.archive_limit == norito::core::max_archive_len()", "true"),
                    ("ChainDiscriminantGuard::enter(self.chain)", "()"),
                    ("Self { root, leaf_count }", "Self { root, leaf_count: NonZeroU64::MIN }"),
                    ("&& !decode_limits_active()", ""),
                    ("PREPAID_VALIDATION.get() != 0", "false"),
                    ("cell.set(Some(discriminant))", "cell.set(None)"),
                    ("cell.set(self.0)", "()"),
                    ("        &self.root\n", "        &other.root\n"),
                    ("ENCODE_VALUE_NESTING_DEPTH.get() == 0", "true"),
                    (".min(usize::MAX as u64)", ".min(0)"),
                    ("current_decode_flags_effective()", "None"),
                    (".unwrap_or_else(|| CHAIN_DISCRIMINANT.load(Ordering::Relaxed))", ".unwrap_or(0)"))
        self.reject("effect_digest",
                    ("effect.ordinal != self.count", "false"),
                    ("incarnation: value.incarnation", "incarnation: other"),
                    ("scope: value.scope", "scope: Default::default()"),
                    ("supply_after: &v.supply_after", "supply_after: &v.supply_before"),
                    ("authorization_context: value.authorization_context", "authorization_context: value.authority_digest"),
                    ("&self.count.to_le_bytes()", "&self.count.to_be_bytes()"),
                    ("effect_digest.as_ref()", "&[]"))

    def test_native_effect_capture(self):
        self.reject("effect_capture",
                    ("value.source_after == value.destination_before", "true"),
                    ("!value.amount.is_zero()", "true"),
                    ("!Self::quantity_kind_arithmetic_matches(kind)", "false"),
                    ("!self.quantity_kind_matches_live_lifecycle(kind?)", "false"),
                    ("!state.quantity_pre_state_matches(&write_plan)", "false"),
                    ("!permits_complete || !post_state_matches", "false"),
                    ("CoverageGap::PartialTypedOperation", "CoverageGap::RawQuantityWrite"),
                    ("scope: *destination.scope()", "scope: source.scope"),
                    ("source_after: &delta.from_balance_after", "source_after: &delta.to_balance_after"),
                    # The shortcut may skip only the lookup that was just made for
                    # the same live definition and incarnation.
                    ("if !self.quantity_post_state_matches(plan) {", "if false {"),
                    (".filter(|(id, token)| !plan.retires(id, *token))", ""),
                    ("id == balance.definition && *token == balance.incarnation", "id == balance.definition"),
                    ("QuantityKindInput::Retire(..) => None,", "QuantityKindInput::Retire(id, token) => Some(retired(id, token)),"),
                    ("if !tape_matches {", "if false {"),
                    ("position + 1 != end", "false"),
                    ("if !check_retired(asset)", "if false"),
                    ("binary_search_by(|&i| writes[i].key.cmp(&key)).is_ok()", "binary_search_by(|&i| writes[i].key.cmp(&key)).is_err()"),
                    ("return (key == hash).then_some(value)", "return Some(value)"),
                    ("rows[pos - 1].0 == *hash", "true"),
                    ("let baseline = self.get(hash)", "let baseline = pending.get(hash)"),
                    ("let current = pending.get(hash)", "let current = self.get(hash)"),
                    ("entry.context != context", "false"),
                    ("if self.context != context", "if false"),
                    ("Some(prefix) if prefix == steps[0].0 => 1", "Some(_) => 1"),
                    ("authority != template.authority", "false"),
                    ("authorization != template.authorizations[i]", "false"),
                    ("|| kind != self.kind(template, i)", ""),
                    ("!quantities.iter().all(|v| v.scale() == 0)", "false"),
                    ("templates: projection.templates.clone()", "templates: other.clone()"),
                    ("window.templates.as_slice(),\n            before,", "window.templates.as_slice(),\n            None,"),
                    ("FastpqExecutionEffectKindV1::Transfer(value) => &value.source.asset",
                     "FastpqExecutionEffectKindV1::Transfer(value) => &value.destination.asset"),
                    ("|frozen| frozen.rows(),", "|_| &[][..],"),
                    (".map(|index| self.middle_end + index)", ".map(|index| self.prefix_end + index)"),
                    (".filter(|(hash, _)| self.get(hash).is_none())", ""),
                    ("amount: &template.fee", "amount: &template.amount"),
                    ("append(0).zip(append(1))", "append(1).zip(append(0))"),
                    ("archive.window = Some(self.0)", "archive.window = None"),
                    ("payment.execute(templates)", "payment.execute(&[])"),
                    ("self.commitments.plan_appends(count, &SCRATCH)", "()"),
                    ("pub(in crate::state) fn clear_window(&mut self) {\n        self.window = None;", "pub(in crate::state) fn clear_window(&mut self) {"))
        self.reject("effect_writes",
                    ("world.asset_definitions.has_raw_write()", "false"),
                    ("self.commitments.unsupported(CoverageGap::RawQuantityWrite)", "return"),
                    ("!matches_key(&expected.key)", "false"),
                    ("&expected.before != before", "false"),
                    ("&expected.after != after", "false"),
                    ("self.consumed != self.writes.as_slice().len()", "false"),
                    ("if value.source == value.destination", "if false"),
                    ("plan.consume_balance(&key, before_quantity, after_quantity)", "Ok(())"),
                    ("plan.consume_supply(key, definition.total_quantity(), &after)", "Ok(())"))
        self.reject("effect_authority",
                    ("iroha:fastpq:v1:authority|", "other"),
                    ("digest: crate::fastpq::authority_digest(id)", "digest: other"),
                    ("owner != transcript_authority", "false"),
                    ("iroha:fastpq:quantity-authorization:v1", "other"),
                    ("write_delimited_frame(&self.transcript_authority", "write_delimited_frame(&[]"),
                    ("quantity_authorization::supply_context(frame)", "Some(default)"),
                    ("fastpq_authority_digest_v1 as authority_digest;", "fastpq_authority_digest_v2 as authority_digest;"),
                    ("binary_search_by(|row| row.id.cmp(id))", "binary_search_by(|row| other.cmp(id))"),
                    ("rows.as_slice().len() < rows.capacity()", "true"),
                    ("row.prefix = TransferPrefix::capture(transfer, scratch);", "row.digest = capture(transfer, scratch);"),
                    ("&self.destination == to", "true"),
                    ("&& &self.definition == asset", ""),
                    ("&& self.scale == amount.scale()", ""),
                    ("amount.mantissa().try_to_u64() == Some(self.mantissa)", "true"),
                    ("packer.update(call.as_ref())", "packer.update(&[])"),
                    ("self.find(&delta.from_account)?", "self.find(&delta.to_account)?"),
                    ("== norito::core::WireLayout::Compact.code()", "== other.code()"),
                    ("append_encoded_words(&mut packer, transfer.source.account());\n"
                     "        append_encoded_words(&mut packer, &transfer.destination);",
                     "append_encoded_words(&mut packer, &transfer.destination);\n"
                     "        append_encoded_words(&mut packer, transfer.source.account());"))

    def test_effect_authority_subject(self):
        self.reject("effect_reader",
                    ("fastpq_authority_digest_v1(&authority())", "Hash::new([])"),
                    ("hex::encode(authority().encode())", "hex::encode([])"))
        self.reject("effect_subject",
                    ("iroha:contract-address:v1", "other"),
                    ("preimage.extend_from_slice(network_id.as_bytes())", "preimage.clear()"),
                    ("iroha:contract-subject:v1", "other"),
                    ("&[self.as_str().as_bytes()]", "&[]"),
                    ("Self::assemble(AccountClass::Protocol", "Self::assemble(AccountClass::SingleKey"),
                    ("write_frame(sink, domain.as_bytes())", "write_frame(sink, &[])"),
                    ("encode_adaptive(self)", "vec![]"))
        self.reject("effect_frame",
                    ("self.subject != expected", "false"),
                    ("binding.lifecycle.active_code_hash.as_ref() != Some(code_hash)", "false"),
                    ("context.contract_subject.clone()", "self.authority.clone()"),
                    ("authority: self.effect_authority()", "authority: self.authority.clone()"),
                    ("*authority != context.contract_subject", "false"),
                    ("!authorization.descends_from(root)", "false"),
                    ("transcript_authority: authority.clone()", "transcript_authority: other"))

    def test_grant_reader(self):
        self.reject("adapter", ("pub mod grants;", ""))
        self.reject("grant_reader",
                    ("ContractAddress::derive(network, &self.deployer, self.nonce, self.space)", "fabricated()"),
                    ("address.subject_id()", "self.deployer.clone()"),
                    ("&link.account == self.account && link.id == role.id", "true"),
                    ("&value.contract == address && &value.permission == name", "true"),
                    ("ContractPermissionScopeV1::Chain { .. } => None", "ContractPermissionScopeV1::Chain { .. } => Some(())"),
                    ('("CanTransferAsset", &leg.source)', '("CanTransferAsset", &leg.destination)'),
                    ('("CanBurnAsset", id)', '("CanTransferAsset", id)'),
                    ("self.direct.contains(&required)", "true"),
                    ("r.permissions.contains(&required)", "true"),
                    ("manifest.code_hash != Some(code)", "false"),
                    ("manifest.abi_hash != Some(f.abi)", "false"),
                    ("&provenance.signer != f.publisher", "false"),
                    ("provenance.signature.verify(f.publisher, &bytes).ok()?;", ""),
                    ("candidates.next().is_some()", "false"),
                    ("entry.kind != EntryPointKind::Kotoage", "false"),
                    ("[f.dispatch, f.before, f.after]", "[f.dispatch]"),
                    ("live.subject != &subject.address.subject_id()", "false"),
                    ("live.lifecycle.active_code_hash != Some(code)", "false"),
                    ("live.lifecycle != f.dispatch.lifecycle", "false"),
                    ("live.lifecycle.is_held_at(height)", "false"),
                    ("live.caller.account != sender", "false"),
                    ("live.reverse != f.dispatch.reverse", "false"),
                    ("&binding.alias == alias", "true"),
                    ("root.dispatch.address != &invocation.contract_address", "false"),
                    ("root.dispatch.code != invocation.expected_code_hash", "false"),
                    ("root.selector != invocation.entrypoint", "false"),
                    ("sender = frame.dispatch.subject;", "sender = signer;"),
                    ("self.quantity_effects(pin, committed, expected, source)?", "unverified"),
                    ("calls.len() != traces.len()", "false"),
                    ("Executable::ContractCall(invocation)", "Executable::Ivm(invocation)"),
                    ("let leaf = path.last()?", "let leaf = path.first()?"),
                    (".allowed(signed.authority(), review.protected, leaf)", ".allowed(signed.authority(), &[], leaf)"),
                    ("Plan::contract(&leaf.subject.address, op.clone())", "Plan::account(signer, op.clone())"),
                    ("source.account() == signer", "false"),
                    ("!protected.contains(source.account())", "true"),
                    ("actor_before.exact_debit(&actor, op)", "true"),
                    ("actor_before.account != &actor", "false"),
                    ("definition.balance_scope_policy() != AssetBalancePolicy::Global", "false"),
                    ("id.definition() == definition.id()", "true"),
                    ("id.scope() == &AssetBalanceScope::Global", "true"),
                    ("global(&leg.source) && global(&leg.destination)", "true"),
                    ('name.as_ref() == "AssetOps"', "true"),
                    ("if asset_ops && global(id)", "if global(id)"),
                    ("return asset_ops && global(id)", "return global(id)"),
                    ("definition.owned_by() == &actor", "true"),
                    ("definition.balance_scope_policy() == AssetBalancePolicy::Global", "true"),
                    ("definition.mintable() == Mintable::Once", "true"),
                    ("definition.total_quantity().is_zero()", "true"),
                    ("verify_call(&call, &plans)?;", ""))

    def test_native_grant_owners(self):
        self.reject("grant_identity",
                    ("self.revision == 0", "false"),
                    ("self.active_code_hash != self.retained_code_hash", "false"),
                    ("height < hold.expires_at_height", "true"),
                    ("world.contract_subject_bindings", "other"))
        self.reject("grant_manifest",
                    ("Some(Self::C10", "Some(Self::Baseline"),
                    ("EntrypointAuthorizationV1", "untrusted"),
                    ("self.signature_payload()", "other"))
        self.reject("grant_entry",
                    ("transaction.authority() != authority", "false"),
                    ("ensure_contract_invocation_code_hash(call, identity.code_hash)?", ""),
                    ("self.authority = caller.contract_subject.clone();", ""),
                    (".with_parent(self.current_entrypoint_authorization.clone())", ""),
                    ("declaration != authorization", "false"),
                    ("grant.contract == *contract_address", "true"),
                    ('permission.payload().get() == "null"', "true"))
        self.reject("grant_apply",
                    ("self.authority != parent_subject.subject", "false"),
                    ("binding.lifecycle.revision != self.lifecycle_revision", "false"),
                    ("live_alias_binding != self.contract_alias_binding", "false"),
                    ("live_code_hash != self.code_hash", "false"),
                    ("!authorization.descends_from(root)", "false"))
        self.reject("grant_tokens",
                    ("world.account_roles_iter(authority)", "roles"),
                    ("JsonObjectKey::visit_json_key_text_checked(self.account()", "other"),
                    ('out.push_str("#dataspace:")', "omit_scope()"),
                    ("CanUseContractPermission", "any"),
                    ("CanBurnAsset", "CanTransferAsset"),
                    ("::norito::json::to_value", "wrong"))

    def test_ordinary_purpose_reader(self):
        self.reject("adapter", ("pub mod purposes;", ""))
        self.reject("purpose_reader",
                    ("Self::account(address.subject_id(), operation)", "Self::account(signer, operation)"),
                    ("fastpq_authority_digest_v1(&self.authority)", "reported_authority"),
                    ("leg.amount.is_zero()", "false"),
                    ("leg.source.definition() != leg.destination.definition()", "false"),
                    ("legs.is_empty()", "false"),
                    ('"asset transfer"', '"atomic asset transfer batch"'),
                    ('"independent asset transfer batch"', '"asset transfer"'),
                    ('"ordinary-burn"', '"ordinary-mint"'),
                    ("iroha:fastpq:supply-authorization:v1", "other"),
                    ("iroha:fastpq:quantity-authorization:v1", "other"),
                    ('"implicit-receive"', '"existing-account"'),
                    ("Some(authority.clone())", "None"),
                    ("encode_canonical(&bindings)", "encode_canonical(&[])"),
                    ("u64::try_from(frame.len()).ok()?.to_le_bytes()", "0u64.to_le_bytes()"),
                    ("Hash::new(&frame)", "Hash::new([])"),
                    ("id.definition().encode() == effect.definition", "true"),
                    ("amount.encode() == effect.amount", "true"),
                    ("leg.source.encode() == source.id", "true"),
                    ("leg.destination.encode() == destination.id", "true"),
                    ("id.encode() == balance.id", "true"),
                    ("plans.is_empty().then(Vec::new)", "Some(vec![])"),
                    ("statement.effects.is_empty()", "false"),
                    ("for index in 0..purpose.count", "for index in 0..1"),
                    ("u32::try_from(ordinal).ok()? != effect.ordinal", "false"),
                    ("purpose.authority_digest != effect.authority_digest", "false"),
                    ("purpose.authorization_context != effect.authorization_context", "false"),
                    ("!plan.operation.matches(usize::try_from(index).ok()?, effect)", "false"),
                    ("rows.next().is_none().then_some(approved)", "Some(approved)"))

    def test_native_purpose_owners(self):
        self.reject("purpose_scope",
                    ("AssetBalancePolicy::DataspaceRestricted, None", "AssetBalancePolicy::Global, None"),
                    ("Transfer::asset_quantity(asset_id, amount, to)", "Transfer::asset_quantity(asset_id, amount, from)"),
                    ("resolve_asset_id_for_scope_hint(source_id, source_dataspace)", "resolve_asset_id_for_current_scope(source_id)"),
                    ("resolve_asset_id_for_scope_hint(destination_id, destination_dataspace)", "resolve_asset_id_for_current_scope(destination_id)"),
                    ("if has_direct || has_role", "if true"))
        self.reject("purpose_groups",
                    ("self.mode() == &BatchMode::Atomic", "false"),
                    ("Err(error) if self.mode() == &BatchMode::Independent", "Err(error)"),
                    ("atomic asset transfer batch", "asset transfer"),
                    ("independent asset transfer batch", "asset transfer"),
                    ("plan.prechecked_delta.clone()", "other"),
                    ("amount: plan.amount.clone()", "amount: other"),
                    ("destination_id: self.event_destination_id", "destination_id: self.destination_id"),
                    ("self.plans\n"
                     "                            .iter()\n",
                     "self.plans\n"
                     "                            .iter()\n"
                     "                            .rev()\n"),
                    ("let persisted = !store.controls.is_empty()", "let persisted = false"),
                    ("store.find(event_source_id.definition()).cloned()", "None"),
                    ("PreparedTransferControl::Required(before)", "PreparedTransferControl::Required(None)"),
                    ("if store.controls.is_empty() {", "if false {"),
                    ("if record.blacklisted {", "if false {"),
                    ("source_balance != &self.prechecked_delta.from_balance_before", "false"),
                    ("|| *expected == Quantity::zero()", "|| true"),
                    ("&control != control_before", "false"),
                    ("account.metadata(),\n            Some(&state_transaction.world),", "account.metadata(),\n            None,"),
                    ("Ok(store.find(asset_definition_id).cloned())", "Ok(None)"))
        self.reject("purpose_frames",
                    ("alloc::string::String, bool", "alloc::string::String, u8"),
                    ("owner.cloned()", "None"),
                    ("&bindings.to_vec()", "&[]"),
                    ("u64::try_from(part.len()).ok()?.to_le_bytes()", "0u64.to_le_bytes()"),
                    ("Some(Hash::new(&frame))", "Some(Hash::new([]))"),
                    ("encode_canonical_with_prefix(value, &[])", "encode_canonical_with_prefix(value, &[0])"),
                    ("crate::schema::identity::frame_hash::<T>()", "[0; 16]"),
                    ("w.write_all(&self.length.to_le_bytes())", "w.write_all(&self.length.to_be_bytes())"),
                    ("w.write_all(&self.checksum.to_le_bytes())", "w.write_all(&[0; 8])"),
                    ("header.write_padded(writer, padding)", "header.write_padded(writer, 0)"),
                    ("base_flags, no_prefix)", "base_flags, other_prefix)"),
                    ("Header::SIZE\n        .checked_add(padding)\n        .and_then(|size| size.checked_add(measured.payload_len))",
                     "Header::SIZE\n        .checked_add(measured.payload_len)"),
                    ("prefix(writer, frame_len)?;\n    Ok((work, measured))", "Ok((work, measured))"),
                    ("let payload_len = first_payload.len", "let payload_len = 0"),
                    ("first_payload.digest.sum64()", "0"),
                    ("finalized_encode_flags(base_flags, compact_len_used())", "base_flags"),
                    ("(*self).serialize(encoder)", "Ok(())"))

    def test_native_effect_publication(self):
        self.reject("effect_inventory",
                    (".ordered_transaction_digest()", ".hash()"),
                    ("captured.entry_hash() != call", "false"),
                    ("captured.route() != expected.route()", "false"),
                    ("execution_kind: expected.execution_kind()", "execution_kind: protocol"),
                    ("FastpqSourceExecutionKindV1::ProtocolPurpose", "FastpqSourceExecutionKindV1::ExecutionCall"))
        self.reject("effect_witness",
                    ("effect_count: original.count()", "effect_count: 0"),
                    ("effects_digest: original.digest()?.into()", "effects_digest: [0; 32]"),
                    ("present != self.journal.entry_count()", "false"),
                    ("manifest.coverage = if journal.unsupported.is_some()", "manifest.coverage = if false"),
                    ("write.key.as_slice() != KEY", "false"),
                    ("write.value.as_slice() != self.source.manifest_bytes.as_slice()", "false"),
                    ("block != committed.block_hash()", "false"),
                    ("execution != committed.commitment().execution", "false"),
                    ("!= &leaf.effects_digest", "!= &digest"),
                    ("state.retain_quantity_source_witness(drained)", "None"),
                    (".manifest(leaves.as_slice(), source_count, workers.as_deref())", ".manifest(&[], source_count, workers.as_deref())"),
                    ("workers.filter(|pool| pool.current_num_threads() > 1)", "workers.filter(|_| false)"),
                    ("rayon::join(left, right)", "left()"),
                    ("pool.in_place_scope(|scope| {", "pool.scope_fifo(|scope| {"),
                    ("scope.spawn(move |_| right())", "drop(right)"),
                    ("self.entries,\n            leaves,", "&[],\n            leaves,"))

    def test_monetary_fields(self):
        self.reject("definition",
                    ("pub total_quantity: Quantity", "pub total_quantity: Numeric"),
                    ("pub balance_scope_policy", "pub other_policy"),
                    ("pub mintable: Mintable", "pub mintable: u32"))
        self.reject("quantities",
                    ("Owned<Quantity>", "Owned<Numeric>"),
                    ("payload[scale_start] = 4", "payload[scale_start] = 8"),
                    ("self.scale().to_le_bytes()", "self.scale().to_be_bytes()"),
                    ("pub(super) scale: u32", "pub(super) scale: u8"))

    def test_block_selection_and_closed_ordered_rows(self):
        self.reject("rows",
                    ("MAX_STATE_PROOF_ROWS_V1: usize = 32", "MAX_STATE_PROOF_ROWS_V1: usize = 33"),
                    ("MAX_STATE_PROOF_KEY_BYTES_V1: usize = 4096", "MAX_STATE_PROOF_KEY_BYTES_V1: usize = 8192"),
                    ("SumeragiRootScope::Global", "SumeragiRootScope::Lane"),
                    ("self.height < 2", "self.height < 1"),
                    ("self.height != block.height()", "false"),
                    ("self.block_hash != block.header().hash()", "false"),
                    ("self.schema_hash != schema.digest()", "false"),
                    ("block.execution().world_state_root", "block.execution().parent_world_state_root"),
                    ("expected.is_empty()", "false"),
                    ("self.rows.len() != expected.len()", "false"),
                    ("&pair[0].key) >= ", "&pair[0].key) > "),
                    ("schema.check_key(&key.table, &key.key).is_err()", "false"),
                    ("row.position != *key", "false"),
                    ("row.value.as_deref()", "None"))

    def test_lookup_route_and_hash_inputs(self):
        self.reject("point",
                    ("iroha:keyed-state:radix:blake3:v1", "iroha:keyed-state:radix:blake3:v2"),
                    ("byte == b'.'", "byte == 0"),
                    ("std::iter::once(0)", "std::iter::once(1)"),
                    ("bit % 9", "bit % 8"),
                    ("offset == 0 ||", "false ||"),
                    ("self.table.len() as u64", "self.table.len() as u32"),
                    ("h.update(DOMAIN).update(&[tag])", "h.update(DOMAIN)"),
                    ("&(value.len() as u64).to_le_bytes(), value", "value"),
                    ("hash(3, &[&self.key, &self.value])", "hash(3, &[&self.value])"),
                    ("left.count.checked_add(right.count)?", "left.count.wrapping_add(right.count)"),
                    ("&bit.to_le_bytes()", "&0u32.to_le_bytes()"),
                    ("hash(5, &[schema,", "hash(5, &["),
                    ("self.steps.iter().rev()", "self.steps.iter()"),
                    ("step.sibling.count == 0", "false"),
                    ("step.bit >= bit", "step.bit > bit"),
                    ("rank.checked_add(step.sibling.count)?", "rank"),
                    ("summary.root(schema) == *root", "true"),
                    ("open.key == searched &&", "true &&"),
                    ("open.key != searched", "true"),
                    ("(None, value) => value.is_none()", "(None, _) => true"))

    def test_adjacent_neighbors_and_complete_interval(self):
        self.reject("range",
                    ("MAX_RANGE_ROWS: usize = 8_192", "MAX_RANGE_ROWS: usize = 16_384"),
                    ("self.proof.terminal?.key == self.key.digest()", "true"),
                    ("lower >= end", "lower > end"),
                    ("self.rows.len() != rows.len()", "false"),
                    ("before.key >= key", "before.key > key"),
                    ("(rank + 1, count)", "(rank, count)"),
                    ("*raw < lower", "false"),
                    ("*raw >= end", "*raw > end"),
                    ("rows[i - 1].0 >= *raw", "rows[i - 1].0 > *raw"),
                    ("rank != next", "rank < next"),
                    ("value_digest(&digest, value)", "digest"),
                    ("after.key.table.as_str() < table", "false"),
                    ("after.key.key.as_slice() < end", "false"),
                    ("return rank == next;", "return rank >= next;"),
                    ("EMPTY.root(schema) == *root", "true"),
                    ("next == total", "next <= total"))

    def test_schema_and_world_owners(self):
        self.reject("schema",
                    ("CELL_KEY: &[u8] = &[]", "CELL_KEY: &[u8] = &[0]"),
                    ("key != CELL_KEY", "false"),
                    ("selection.commitment_profile != profile_id()", "false"),
                    ("schema.digest() != expected_digest", "false"))
        self.reject("tables",
                    ('"world.smart_contract_state"', '"world.contract_instances"'),
                    ("schema::<StatePath>()", "schema::<String>()"),
                    ("schema::<Vec<u8>>()", "schema::<u64>()"),
                    ("schema::<AssetValue>()", "schema::<u64>()"),
                    ('"world.asset_definitions"', '"world.asset_metadata"'))

    def test_external_transaction_and_matching_output(self):
        self.reject("transaction",
                    ("self.height() > 1", "true"),
                    ("transaction.network_id() == Some(network)", "true"),
                    ("transaction.verify_signature().is_ok()", "true"),
                    ("committed.verify_inclusion_in_block(&self.0.block)", "true"),
                    ("committed.result().is_ok()", "true"),
                    ("self.entrypoint_hash != self.entrypoint.hash()", "false"),
                    ("self.output_hash != HashOf::new(&self.output)", "false"),
                    ("input_index != self.entrypoint_proof.leaf_index()", "false"),
                    ("block.validate_output_merkle_cache().is_err()", "false"),
                    ("self.output_proof.leaf_index(), &self.output", "input_index, &self.output"),
                    ("self.output_proof.verify(&self.output_hash, &outputs)", "true"))
        self.reject("output",
                    ("super::execution_output::governance_start_row_count_v1(outputs)", "0usize"),
                    ("row.network_index() == Some(input_index)", "true"),
                    ("ExecutionOutputRef::Network(*index)", "ExecutionOutputRef::Network(0)"),
                    ("TransactionResultRef::C10(&row.result)", "TransactionResultRef::Baseline(governance_start_result())"),
                    ("self.as_ref().is_ok()", "true"))

    def test_bare_codec_and_exact_capture(self):
        self.reject("bare",
                    ("core::default_encode_flags()", "0"),
                    ("COMPACT_LEN: u8 = 0x02", "COMPACT_LEN: u8 = 0x04"),
                    ("write_seq_len(writer, len)?", "write_varint_len(writer, len)?"),
                    ("matches!(self, Self::Vector) ||", "false ||"),
                    ("write_byte_slice(writer, self, SequenceShape::Vector)", "writer.write_all(self)"),
                    ("serialize(&self.as_ref(), writer)", "serialize(&\"\", writer)"))
        self.reject("capture",
                    ("bare(key, writer)", "bare(&0, writer)"),
                    ("norito::codec::encode_adaptive_into(value", "norito::codec::encode_adaptive_into(&0"),
                    ("builder.push(&key.key, value.bytes())?", "builder.push(&key.key, &[])?"),
                    ("predecessor.get(&key.key) != before", "false"),
                    ("next.replace(&key.key, after)?", "next.replace(&key.key, before)?"))

    def test_execution_publication_and_recovery_are_distinct(self):
        self.reject("provider",
                    ("native.result() != tip.result()", "false"),
                    ("native.core_hash() != tip.core_hash()", "false"),
                    ("&execution.root() != tip.commitment().execution.world_state_root.as_ref()", "false"),
                    ("cut.published.root().into()", "cut.execution.as_ref().unwrap().root().into()"),
                    ("execution.schema.digest != schema.digest", "false"),
                    ("execution: Some(execution.tree.clone())", "execution: Some(published.clone())"))
        self.reject("recovery",
                    ("captured != claim.certified", "false"),
                    ("execution: None", "execution: Some(published.clone())"),
                    ("next.commitment().execution.parent_world_state_root != claim.certified", "false"),
                    ("header.parent_result == claim.tip.result()", "true"),
                    ("actual != retained", "false"),
                    ("KeyedStateRoot(cold.root())", "KeyedStateRoot(cut.published.root())"),
                    ("block.commitment().execution.world_state_root.payload() != &execution.root()", "false"),
                    # The Taira reader compares the archive's original pair in the
                    # same way as the readers of ordinary history.
                    ("taira_snapshot_header(view, claim, successor_hash)", "taira_snapshot_header(view, claim, claim.tip.iroha_hash())"),
                    (".parent_world_state_root\n            != claim.certified", ".world_state_root\n            != claim.certified"),
                    ("|| block.root_scope() != claim.tip.root_scope()\n        {\n            return Err(Error::Capture(\n                \"restored Taira",
                     "{\n            return Err(Error::Capture(\n                \"restored Taira"),
                    ("CertifiedChain::certified_taira_replay_tip(&view)", "CertifiedChain::unchecked_taira_tip(&view)"),
                    ("fields.world.runtime_selection.get()\n                != fields.world.runtime_selection.get_before_block()", "false"),
                    ("read_durable_pinned_block(view.kura(), successor, successor_hash, &budget)", "Ok(view.kura().cached(successor))"),
                    (".verify_executed_successor(&parent, current, &budget)", ".accept(current)"),
                    ("is_none_or(|count| count < 2)", "is_none_or(|count| count < 1)"),
                    ("self.read_execution_pair::<false>(view, height,", "self.read_execution_pair::<true>(view, height,"),
                    ("verify_boundary_source(current, parent, authority.projection())?", "()"),
                    ("if !current.extends(&parent.parent)", "if false"),
                    (".validate_successor(current.schedule)", ".validate_successor(parent.schedule)"),
                    ("native_acquisition::NativeCarrierAcquisition::new(\n            kura,\n            index,\n            expected,",
                     "native_acquisition::NativeCarrierAcquisition::new(\n            kura,\n            index,\n            actual,"),
                    ("Hash::new(bytes.as_slice()) != audited", "false"),
                    ("if !kura.has_taira_archive() {", "if kura.taira_origin().is_none() {"),
                    ("|| tip.height() <= pins.last_archived", ""),
                    ("|| parent.result() != pins.archived_result", ""),
                    ("tip.height() == first && tip.result().0 != pins.current_result", "false"),
                    ("kura.get_durable_block_hash(index) != Some(hash)", "false"),
                    ("instance: origin.instance()", "instance: parent.instance()"),
                    ("(self.upgrade_checkpoint()? == &selected.checkpoint)", "true"),
                    ("self.taira_history.is_some()", "self.taira_origin().is_some()"),
                    ("&& self.foundation_block == block", ""),
                    ('QueryExecutionFail::Conversion("missing Taira replay authority".into()).into()', "PrefixVerifierContext::default()"),
                    (".certify_snapshot_pair(view, successor_hash)", ".certify_snapshot_pair(view, view.latest_block_hash())"),
                    ("certify_current_replay_pair(view, boundary.last_archived)", "certify_current_replay_pair(view, 0)"),
                    ("if receipt.height() == height.get() as u64 {", "if receipt.height() != height.get() as u64 {"),
                    ("self.prepare_executed_successor(parent, &current, budget, None, None)?", "unchecked(parent, &current)"),
                    ("CheckedFrameRef::from_original(parent),\n"
                     "        CheckedFrameRef::from_original(current),",
                     "CheckedFrameRef::from_original(current),\n"
                     "        CheckedFrameRef::from_original(current),"),
                    ("executed_projected_successor_authority_with_probe(parent, current, budget, || {})",
                     "executed_projected_successor_authority_with_probe(current, current, budget, || {})"),
                    ("read_durable_pinned_block_bounded(kura, index, expected, budget, usize::MAX)",
                     "read_durable_pinned_block_bounded(kura, index, actual, budget, usize::MAX)"),
                    ("self.taira_origin()?;\n        self.taira_history.as_ref()", "self.taira_history.as_ref()"),
                    (".audited.get()?.anchor)", ".selected.anchor)"),
                    (".audited.get()?.wire_hashes)", ".selected.wire_hashes)"))

    def test_modified_reader_is_extracted_before_digest_check(self):
        path = self.iroha / "crates" / proof.FILES["rows"]
        read = Path.read_text
        changed = read(path).replace("if expected.is_empty()", "if false")
        self.assertIn("if false", changed)

        def altered(file, *args, **kwargs):
            return changed if file == path else read(file, *args, **kwargs)

        with patch.object(Path, "read_text", altered):
            with self.assertRaisesRegex(ValueError, "keyed State rows .*rows"):
                proof.check(proof.sources(self.iroha))


if __name__ == "__main__":
    unittest.main()
