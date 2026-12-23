# SPDX-License-Identifier: Apache-2.0
"""Guard the point proof, local comparison and signed release boundary."""
import os
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "scripts"))
import check_state_evidence as proof
import state_layout


class StateEvidenceTests(unittest.TestCase):
    def test_deployed_layout(self):
        src = state_layout.project()
        self.assertEqual(state_layout.TARGET.read_text(), src)
        self.assertEqual(src.count('  | "'), 20)
        self.assertEqual(src.count('    ⟨'), 606)
        self.assertIn('⟨"Positions", (some .name), .position⟩', src)
        self.assertIn('⟨"CoverPolicyPayoutAmount", (some .integer), (.scalar .quantity)⟩', src)

    def test_malformed_layout(self):
        src = (proof.ROOT / "contracts/dlmm/dlmm_pool.ko").read_text()
        for broken in (src.replace("decimal debt_quote;", "quantity debt_quote;"),
                       src.replace("quantity shares;", "quantity credit_base;"),
                       src.replace("seiyaku DlmmPool", "seiyaku OtherPool"),
                       src + "\nstate int Positions;", src + "\nstate Unsupported Extra;",
                       src + "\nstate bytes Secret;", src + "\nstate StateMap<bytes, int> Unchecked;"):
            with self.assertRaises(ValueError):
                state_layout.layout("dlmm.dlmm_pool", broken)

    def test_compiled_layout(self):
        rows = ["owner Field - schema", "owner Map key value"]
        complete = [*reversed(rows), *state_layout.EXCLUDED]
        state_layout.compare(rows, complete)
        for altered in (complete[:-1], complete[1:], complete + [rows[0]],
                        ["owner Map other value", *complete[1:]],
                        ["owner Map key stale", *complete[1:]]):
            with self.assertRaisesRegex(ValueError, "schema mismatch"):
                state_layout.compare(rows, altered)

    def test_lean_and_iroha(self):
        iroha = Path(os.environ.get("SORASWAP_IROHA_ROOT", proof.ROOT.parent / "iroha"))
        sources = proof.lean_sources() | proof.iroha_sources(iroha)
        proof.validate(sources)
        for name, fragment in (
            ("StateRoot", "iroha:contract-state:key:v1"), ("StateRoot", "SeedHash.encode 8 n"),
            ("StateTree", "right query s.bit = right k s.bit"), ("StatePoint", "k ≠ key q"),
            ("StatePoint", "p.path = q"), ("StateOpening", "s.bit.toNat < 256"),
            ("StateCompare", "payments (es.take event) ≤ op"), ("StateCompare", "op < payments es"),
            ("StateIndex", "side i w false l"), ("StateIndex", "Indexed 0 t"),
            ("StateCompare", "(candidate es i op path).all"), ("StateHistory", "PostedHistory.batch x :: batches t rest"),
            ("StateCell", "vs.all Option.isSome = true"), ("StateCell", "raw.length ≤ 512 * 1024"),
            ("StateCatalog", "if stable path raw es"), ("StateCatalog", "s path = raw"),
            ("StateCatalog", "l.foldl apply s k = v"), ("StateCatalog", "Event.payment ∉ es"),
            ("NativeStateCatalog", "owners f.ticket.address = some f.ticket.contract"),
            ("NativeStateCatalog", "StateCatalog.Bound codec owners"),
            ("NativeStateCatalog", "NativeStateEvidence.Report entries"),
            ("point_size", "512 * 1024"), ("resident", "branch_hash(bit, &prefix(&left.first, bit)"),
            ("StateJournal", "p.path = path"), ("StateJournal", "ps.map Proof.path = needed es"),
            ("StateRecord", "pack s.digest xs = raw"), ("StateRecord", 'short "DlmmPool::Position"'),
            ("StateCell", "s.field.key = key.map Value.kind"), ("StateCell", "StateRoot.hash (utf8 address)"),
            ("StateReading", "f.ticket = t ∧ t.address = addr"), ("StateReading", "a.event = b.event"),
            ("StateReading", "external label"), ("StateHistory", "app.ticket = f.ticket"),
            ("StateHistory", "StateCompare.payments f.events = b.ops.length"),
            ("NativeStateEvidence", "ins.map (install c)"), ("NativeStateEvidence", "anchor.root = StatePoint.commitment db"),
            ("NativeStateEvidence", "StateJournal.Valid (StatePoint.read db)"),
            ("tree", "step.bit >= 256"), ("point", "self.value.len() > MAX_CONTRACT_STATE_PROOF_VALUE_BYTES_V1"),
            ("paths", "hex::encode(key)"), ("record", "KRV1"), ("key", "state_value_schema_hash_v1"),
            ("comparator", "binding.code_hash != contract.code_hash()"),
            ("comparator", "self.next == Some(self.expected.len())"),
            ("core", "check.get(&key, None)"), ("core", "check.instruction(instruction)"),
            ("core", "check.set(&key, &stored)"), ("core", "check.delete(&key)"),
            ("core", "check.len(key, length)"), ("core", "check.has(key, present)"),
        ):
            with self.subTest(module=name, fragment=fragment):
                self.assertIn(fragment, sources[name])
                altered = sources[name].replace(fragment, "changed", 1)
                with self.assertRaisesRegex(ValueError, name):
                    proof.validate(sources | {name: altered})


if __name__ == "__main__":
    unittest.main()
