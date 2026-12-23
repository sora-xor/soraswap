# SPDX-License-Identifier: Apache-2.0
"""Drift controls for the reviewed external transaction path in Iroha."""
import os
from pathlib import Path
import sys
import unittest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
import check_carrier_admission as proof
import compare_carrier_ids as vectors


class CarrierVectors(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.rows = vectors.fixtures()

    def test_coverage(self):
        self.assertEqual(len(self.rows), 177)
        self.assertEqual(len({v.label for v in self.rows}), len(self.rows))
        roots = {v.root for v in self.rows}
        self.assertEqual(len(roots), 87)
        for prefix in ("simple-", "large-"):
            self.assertEqual({prefix + name for name in roots},
                             {v.label for v in self.rows if v.label.startswith(prefix)})
        for v in self.rows:
            self.assertEqual(len(v.lean().rstrip().split("\t")), 15)
            self.assertEqual(v.lean().rstrip().split("\t")[-3:], v.native().split()[1:])
            self.assertEqual([len(x) for x in v.values[-2:]], [32, 32])
        sale = next(v for v in self.rows if v.label == "large-launchpad.sale_factory.create_token_sale")
        self.assertEqual(dict(sale.fields)["owning_domain"], "a" * 63 + "." + "b" * 63)

    def test_incomplete_or_reordered_results(self):
        pair = self.rows[:2]
        good = ["matched " + v.label for v in pair]
        for native in (True, False):
            trailer = ["Matched 2 unsigned transactions"] if native else []
            vectors.verify(pair, "\n".join(good + trailer), native)
            for bad in [[], good[:1], good[::-1], good * 2, good + ["unexpected"]]:
                with self.assertRaises(ValueError):
                    vectors.verify(pair, "\n".join(bad + trailer), native)
        with self.assertRaises(ValueError):
            vectors.verify(pair, "\n".join(good), True)


class CarrierAdmission(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        configured = os.environ.get("SORASWAP_IROHA_ROOT")
        root = Path(configured) if configured else next(
            (p / "iroha" for p in ROOT.parents if (p / "iroha/Cargo.toml").is_file()), None)
        if root is None:
            raise unittest.SkipTest("native comparisons require an Iroha workspace")
        cls.src = proof.sources(root)

    def drift(self, *cases):
        for label, key, old, new in cases:
            with self.subTest(label=label, key=key, change=old):
                self.assertTrue(old in self.src[key], f"missing mutation target in {key}")
                changed = self.src[key].replace(old, new)
                with self.assertRaisesRegex(ValueError, f"source for {label}$"):
                    proof.check({**self.src, key: changed})

    def test_inventory(self):
        self.assertEqual(self.src.keys(), proof.FILES.keys())
        proof.check(self.src)
        # Material outside reviewed functions does not move their fingerprints.
        proof.check({name: text + "\n// unrelated\n" for name, text in self.src.items()})

    def test_unique_definitions(self):
        body = proof.functions(self.src["tx"], "matches_inputs")
        with self.assertRaisesRegex(ValueError, "duplicate carrier function matches_inputs"):
            proof.check({**self.src, "tx": self.src["tx"] + "\n" + body})
        with self.assertRaisesRegex(ValueError, "missing carrier function matches_inputs"):
            proof.check({**self.src, "tx": self.src["tx"].replace(body, "")})

    def test_external_identity(self):
        self.drift(
            ("external identity", "signed", "write_enum_tag(writer, 0)", "write_enum_tag(writer, 1)"),
            ("external identity", "signed", "ExternalEntrypointRef(self.payload())", "self.payload()"),
            ("external identity", "signed", "EncodedExternalEntrypoint(&payload)", "payload"),
            ("external identity", "signed", "HashOf::new(&self.payload).as_ref()", "self.hash().as_ref()"),
            ("detached contract call", "routing", "canonical_bytes != builder.encode_payload()", "false"),
            ("detached contract call", "routing", "tx.verify_signature().map_err", "other.verify_signature().map_err"),
            ("submission acknowledgment", "torii", "admitted.status() != StatusCode::ACCEPTED", "false"),
            ("submission acknowledgment", "torii", "accepted_tx.external() != Some(&transaction)", "false"),
        )

    def test_retry_and_queue(self):
        self.drift(
            ("exact retry", "history", "exact |= original == transaction", "exact = true"),
            ("exact retry", "history", "occurrences != 1 || capture()? != Some((height, hash))", "false"),
            ("exact retry", "torii", "committed_replay && !app.queue.is_expired(&transaction)", "committed_replay"),
            ("queue membership", "queue", "tracked.as_accepted().entrypoint_bytes() == transaction.entrypoint_bytes()", "true"),
            ("queue membership", "queue", "if self.txs.contains_key(&hash)", "if false"),
            ("queue membership", "queue", "let _guard = writer;", "drop(writer);"),
            ("queue membership", "tx", "state.has_entrypoint(self.hash_as_entrypoint())", "false"),
        )

    def test_candidate_replay_and_order(self):
        self.drift(
            ("gated owners", "tx", "core::ptr::eq(gated.tx, tx)", "true"),
            ("gated owners", "tx", "gated.verdict.is_ok() && core::ptr::eq(tx, signed)", "true"),
            ("input order", "block", "context.entrypoint_hash != *expected", "false"),
            ("input order", "block", "entrypoints.iter().zip(identities)", "entrypoints.iter().rev().zip(identities)"),
            ("height and duplicates", "block", "transactions.get(&identities.entrypoint_hash)", "None"),
            ("height and duplicates", "block", "height.get() < expected_block_height",
             "height.get() <= expected_block_height"),
            ("height and duplicates", "block", "!seen_hashes.insert(tx_hash)", "false"),
            ("validation before effects", "block", "Self::validate_static_with_snapshot(", "skip_static_checks("),
        )

    def test_execution(self):
        self.drift(
            ("carrier source", "state", ".fill_from_preblock(&sb.world, source)", ".fill_from_preblock(&sb.world, other)"),
            ("carrier source", "tx", "visit(carrier, alias);", "visit(other, alias);"),
            ("output ownership", "producer", "original.call() != call", "false"),
            ("output ownership", "producer", ".filter(|done| !**done)", ""),
            ("output ownership", "producer", "while rows.len() < index {", "while false {"),
            ("output ownership", "producer", "self.rows[self.index] = row;", "self.rows.push(row);"),
            ("output ownership", "producer", "*self.resolved = true;", ""),
            ("output ownership", "producer", "self.transaction.prepare_apply()?;", ""),
            ("output ownership", "producer", "self.witness.commit();", ""),
            ("network order", "network", "order.push(index);", "order.insert(0, index);"),
            ("network order", "network", "order[slot] = source;", "order[source] = slot;"),
            ("network order", "network", ".try_for_each(|&index| self.execute_network_source(index, cache))",
             ".rev().try_for_each(|&index| self.execute_network_source(index, cache))"),
            ("network order", "network", "entries.push(authority.transaction_for(source, index)?);",
             "entries.push(authority.transaction_for(source, 0)?);"),
            ("network order", "network", ".is_some_and(|entries| entries.len() != count)", ".is_some_and(|_| false)"),
            ("source binding", "network", "transaction.current_entrypoint_index != Some(index)", "false"),
            ("source binding", "network", "entries\n                    .get(index)", "entries\n                    .first()"),
            ("source binding", "network", "slot.retain(row);", "drop((slot, row));"),
            ("source binding", "network", "attempt.apply()?;", "drop(attempt);"),
            ("execution seal", "seal", ".stage_prepaid_ordinary_carrier_membership(block, height)",
             ".stage_prepaid_ordinary_carrier_membership(other, height)"),
            ("execution seal", "proposal", "self.chain == chain_discriminant()", "true"),
            ("execution seal", "proposal", "Arc::ptr_eq(original, &current)", "true"),
            ("execution seal", "proposal", "std::ptr::eq(*original, wire)", "true"),
            ("execution seal", "proposal", "&& digest.current()", ""),
            ("execution seal", "model", "verify_ordinary_frame(self, frame).ok()?;", ""),
            ("execution seal", "model", "|| self.lane_merge().is_some()", ""),
            ("execution seal", "bank", "self.payload.charged_source(&self.pool)?", "self.payload"),
        )

    def test_publication(self):
        self.drift(
            ("membership staging", "metadata", "self.stage_prepaid_ordinary_carrier_membership(signed_block, block_height)?;", ""),
            ("membership staging", "carrier", "prepaid.matches(signed_block)", "Ok(true)"),
            ("membership cut", "membership", "expected_current_height != current_height", "false"),
            ("membership cut", "membership", "!undo_latest && latest.transactions.contains(key)", "false"),
            ("membership cut", "membership", "latest_block_ref.swap(Some(current.clone()))",
             "latest_block_ref.swap(None)"),
            ("membership cut", "detached", "&self.original().predecessor_identity", "&new_identity"),
            ("publication generation", "publication", "expected != current_generation", "false"),
            ("publication generation", "publication", "transactions.publish_prepared();", ""),
            ("publication generation", "publication", "world.publish_prepared();", ""),
            ("commit queue", "driver", "self.commits.pop_front()?", "self.commits.pop_back()?"),
            ("commit queue", "driver", "if durable {", "if true {"),
        )


if __name__ == "__main__":
    unittest.main()
