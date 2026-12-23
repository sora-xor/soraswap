# SPDX-License-Identifier: Apache-2.0
"""Offline controls for V1 private numeric transport and the Lean comparison."""
import os
from pathlib import Path
import sys
import unittest
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
import check_private_records as records


class PrivateRecords(unittest.TestCase):
    def test_public_integer(self):
        # ivm::private_input::encode_record for a V1 integer with value 1.
        raw = bytes.fromhex(
            "4e52543000002888baff0c07536379cfacfa925e450e003b000000000000006a672e223423c37502"
            "0400000000352d00000000000000"
            "4e525430000007c039457363b9e1d36bbd31d93dec4a000500000000000000049f20de01e9e72400"
            "0100000001")
        self.assertEqual(records.vectors()[0], (0, 1, 0, raw))
        with patch.object(records, "SCHEMA", bytes(16)):
            with self.assertRaisesRegex(ValueError, "Rust fixtures"):
                records.vectors()

    def test_frame_and_lengths(self):
        rows = records.vectors()
        self.assertEqual(len(rows), 20)
        self.assertEqual({t for t, *_ in rows}, {0, 1, 2})
        self.assertEqual((min(len(r[-1]) for r in rows), max(len(r[-1]) for r in rows)), (98, 163))
        for case, (tag, mantissa, scale, raw) in zip(records.CASES, rows, strict=True):
            with self.subTest(case=case[0]):
                frame = records.numeric.vector(*case)
                self.assertEqual((mantissa, scale), (case[1], case[2] or 0))
                self.assertEqual(records.KINDS[tag], frame["kind"])
                self.assertEqual(raw[54:].hex(), frame["frame_hex"])
                self.assertEqual(int.from_bytes(raw[23:31], "little"), len(raw) - 40)
                self.assertEqual(int.from_bytes(raw[31:39], "little"), records.numeric.crc64(raw[40:]))
                self.assertEqual(raw[39:45], bytes([2, 4, tag, 0, 0, 0]))
                self.assertEqual(raw[45], len(raw) - 46)
                self.assertEqual(int.from_bytes(raw[46:54], "little"), len(raw) - 54)
        self.assertEqual(records.wrap(0, bytes(119))[45], 127)
        with self.assertRaisesRegex(ValueError, "one-byte"):
            records.wrap(0, bytes(120))

    def test_refusal_inputs(self):
        for tag, _, _, raw in records.vectors():
            short, long, flags, kind, inner = records.refusals(tag, raw)
            self.assertEqual((short, long), (raw[:-1], raw + b"\0"))
            self.assertEqual(flags[:39] + b"\2" + flags[40:], raw)
            self.assertEqual(flags[39], 0)
            self.assertNotEqual(kind[41], tag)
            self.assertEqual(kind[54:], raw[54:])
            self.assertEqual(inner[40:54], raw[40:54])
            self.assertNotEqual(inner[54:], raw[54:])
            for rec in (kind, inner):
                self.assertEqual(int.from_bytes(rec[31:39], "little"), records.numeric.crc64(rec[40:]))

    def test_complete_comparison(self):
        def observe(cmd, *, cwd, input, text):
            self.assertEqual(cwd, records.FORMAL)
            self.assertTrue(text)
            self.assertIn("--run", cmd)
            self.assertEqual(Path(cmd[-1]).read_text(encoding="utf-8"), records.LEAN)
            lines = input.splitlines()
            self.assertEqual(len(lines), 120)
            self.assertEqual(sum(line.split()[1] == "-" for line in lines), 100)
            return "".join(line.split()[0] + "\n" for line in lines)

        with patch.object(records.subprocess, "check_output", side_effect=observe):
            self.assertEqual(records.compare(records.FORMAL), (20, 100))
        with patch.object(records.subprocess, "check_output", return_value="int_one\n"):
            with self.assertRaisesRegex(ValueError, "incomplete"):
                records.compare(records.FORMAL)


class PrivateRecordSources(unittest.TestCase):
    def test_source_controls(self):
        configured = os.environ.get("SORASWAP_IROHA_ROOT")
        iroha = Path(configured) if configured else next(
            (p / "iroha" for p in ROOT.parents if (p / "iroha/Cargo.toml").is_file()), None)
        if iroha is None:
            self.skipTest("native controls require an Iroha workspace")
        src = records.sources(iroha)
        records.check_sources(src)
        for key, old, new in [
            ("record", 'frame = "iroha.kotodama.PrivateInputRecordV1"', 'frame = "other"'),
            ("record", "0 => Self::Int,", "0 => Self::Decimal,"),
            ("record", "pub payload: Vec<u8>", "pub payload: Vec<u16>"),
            ("core", "pub const COMPACT_LEN: u8 = 0x02;", "pub const COMPACT_LEN: u8 = 0x04;"),
            ("core", "tag.serialize(writer)", "0u32.serialize(writer)"),
            ("core", "write_byte_slice(writer, self, SequenceShape::Vector)", "Ok(())"),
            ("norito", "core::to_bytes_in_with_prefix(value, &mut out, prefix)?;", "out.clear();"),
            ("norito", "verify_exact_frame_with_layout_code(slot.value()?, bytes, layout_code)", "Ok(())"),
            ("host", "if record.kind != expected", "if false"),
            ("host", "if canonical != frame", "if true"),
            ("host", "raw.len() > MAX_PRIVATE_INPUT_RECORD_BYTES_V1", "raw.len() > 1024"),
        ]:
            with self.subTest(key=key, old=old):
                self.assertIn(old, src[key])
                with self.assertRaises(ValueError):
                    records.check_sources({**src, key: src[key].replace(old, new)})


if __name__ == "__main__":
    unittest.main()
