# SPDX-License-Identifier: Apache-2.0
"""Source drift controls for the compact contract argument digest."""
import os
from pathlib import Path
import sys
import unittest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
import check_argument_source as proof


class ArgumentSource(unittest.TestCase):
    def test_local_path(self):
        proof.compare(proof.local(proof.project_sources()))

    def test_local_changes(self):
        src = proof.project_sources()
        for key, old, new in (
            ("build", "iroha_contract_deploy", "alternative"),
            ("build", "crates/norito", "crates/alternative"),
            ("build", "['blake3']", "['alternative']"),
            ("build", "shutil.copyfile", "skip"),
            ("main", "return call_intent::verify", "return skip"),
            ("verify", "payload: Option<Value>", "payload: Value"),
            ("verify", "Map::new()", "payload"),
            ("verify", "map(norito::json::to_json)", "map(norito::json::to_json_pretty)"),
            ("verify", ".unwrap_or_default()", '.unwrap_or("{}".into())'),
            ("verify", "canonical_arguments.as_bytes()", "input.as_slice()"),
            ("verify", ".to_hex()", ".to_string()"),
            ("verify", "== call.payload_digest_hex", "!= call.payload_digest_hex"),
            ("AssetPayload", "ps.isEmpty", "false"),
            ("AssetPayload", "quote p.1", "quote p.2"),
            ("BodyCodec", "c.toNat < 32", "c.toNat < 31"),
            ("BodyCodec", "8 => ['b']", "8 => ['t']"),
            ("ClientEcho", "s.toUTF8.data.toList", "[]"),
        ):
            with self.subTest(source=key, change=old):
                self.assertIn(old, src[key])
                with self.assertRaises(ValueError):
                    proof.compare(proof.local({**src, key: src[key].replace(old, new)}))

    def test_missing_or_duplicate_writer(self):
        body = "pub fn writer() {\n}\n"
        self.assertEqual(proof.function(body, "writer"), body.strip())
        for source in ("", body * 2):
            with self.assertRaisesRegex(ValueError, "writer"):
                proof.function(source, "writer")


class NativeArgumentSource(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        configured = os.environ.get("SORASWAP_IROHA_ROOT")
        root = Path(configured) if configured else next(
            (p / "iroha" for p in ROOT.parents if (p / "iroha/Cargo.toml").is_file()), None)
        if root is None:
            raise unittest.SkipTest("native projection requires an Iroha workspace")
        cls.src = proof.sources(root)
        proof.check(cls.src)

    def test_native_path(self):
        self.assertEqual(set(proof.REVIEWED), proof.local(self.src).keys() | proof.native(self.src).keys())

    def test_native_changes(self):
        for key, old, new in (
            ("workspace", 'blake3 = "1.8.2"', 'blake3 = "1.8.3"'),
            ("lock", 'name = "blake3"', 'name = "other"'),
            ("manifest", 'features = ["json"]', 'features = []'),
            ("deploy", "pub mod call;", "pub mod other;"),
            ("call", "const ARGUMENT_BYTES: usize = 64 * 1024", "const ARGUMENT_BYTES: usize = 100"),
            ("call", "descriptor.params.is_empty()", "true"),
            ("call", "Map::is_empty", "Map::is_valid"),
            ("call", "(None, None)", "(None, Some(payload))"),
            ("call", "Some(payload),", "None,"),
            ("call", "entrypoint, payload, view)?", "entrypoint, payload, true)?"),
            ("call", "metadata,\n        },\n        payload,", "metadata,\n        },\n        None,"),
            ("json", "pub type Map = BTreeMap<String, Value>", "pub type Map = HashMap<String, Value>"),
            ("bounded", "Children::Object(items.iter())", "Children::Object(items.iter().rev())"),
            ("bounded", "Children::Array(items.iter())", "Children::Array(items.iter().rev())"),
            ("bounded", "Value::Number(number) => write_number_to(*number, output)?",
             "Value::Number(_) => output.push_str(\"0\")?"),
            ("bounded", "native::Number::U64(value) => write_u128_to(u128::from(value), output)",
             "native::Number::U64(_) => write_u128_to(0, output)"),
            ("bounded", "write_json_string_to(key, output)", "output.push_str(key)"),
            ("bounded", "Value::String(text) => write_json_string_to(text, output)",
             "Value::String(text) => output.push_str(text)"),
            ("bounded", "output.push(':')", 'output.push_str(": ")'),
            ("bounded", "self.write_json(output)", "output.clear()"),
            ("bounded", "write_value_to(self, &mut UnboundedJsonSink::new(output), usize::MAX)",
             "write_value_to(self, &mut UnboundedJsonSink::new(output), 0)"),
            ("bounded", "super::escape::write_content(value, self.output)", "self.output.push_str(value)"),
            ("bounded", "write_json_string_content_to(value, output)", "output.push_str(value)"),
            ("escape", "emit(plain)?", 'emit("")?'),
            ("escape", "escaped(char::from(byte))", "escaped(' ')"),
            ("escape", "CONTROLS.get(character as usize)", "CONTROLS.get(0)"),
            ("escape", r"\u001f", r"\u001F"),
            ("escape", r'r"\b"', r'r"\t"'),
            ("escape", "text = &text[1..]", "text = &text[2..]"),
            ("escape", "_mm256_set1_epi8(32)", "_mm256_set1_epi8(33)"),
            ("preflight", "special.trailing_zeros()", "special.leading_zeros()"),
        ):
            with self.subTest(source=key, change=old):
                self.assertIn(old, self.src[key])
                with self.assertRaises(ValueError):
                    proof.check({**self.src, key: self.src[key].replace(old, new)})


if __name__ == "__main__":
    unittest.main()
