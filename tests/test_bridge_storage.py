# SPDX-License-Identifier: Apache-2.0
"""Offline mutations of the reviewed native C10 bridge storage services."""
import os
from pathlib import Path
import sys
import unittest
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
import check_bridge_storage as proof


class BridgeStorage(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        configured = os.environ.get("SORASWAP_IROHA_ROOT")
        cls.iroha = Path(configured) if configured else next(
            (p / "iroha" for p in ROOT.parents if (p / "iroha/Cargo.toml").is_file()), None)
        if cls.iroha is None:
            raise unittest.SkipTest("native bridge storage checks require an Iroha checkout")
        cls.src = proof.sources(cls.iroha)
        proof.check(cls.src)

    def reject(self, *changes):
        for key, old, new in changes:
            with self.subTest(source=key, changed=old):
                self.assertIn(old, self.src[key])
                with self.assertRaisesRegex(ValueError, "bridge storage .*" + key):
                    proof.check({**self.src, key: self.src[key].replace(old, new)})

    def test_service_projection(self):
        self.reject(
            ("dispatch", "STATE_SCAN: u32 = 0x01_0038", "STATE_SCAN: u32 = 0x01_014E"),
            ("dispatch", "QUANTITY_GT: u32 = 0x01_014E", "QUANTITY_GT: u32 = 0x01_0038"),
            ("dispatch", "STATE_DEL: u32 = 0x52", "STATE_DEL: u32 = 0x56"),
            ("dispatch", "QUANTITY_LE: u32 = 0x01_014D", "QUANTITY_LE: u32 = 0x01_014E"),
        )

    def test_dispatch(self):
        self.reject(
            ("dispatch", "SYSCALL_STATE_GET: u32 = 0x50", "SYSCALL_STATE_GET: u32 = 0x51"),
            ("dispatch", "SYSCALL_STATE_SET: u32 = 0x51", "SYSCALL_STATE_SET: u32 = 0x50"),
            ("dispatch", "SYSCALL_BUILD_PATH_KEY_NORITO: u32 = 0x56", "SYSCALL_BUILD_PATH_KEY_NORITO: u32 = 0x55"),
            ("dispatch", "SYSCALL_STATE_VALUE_ENCODE: u32 = 0x01_0035", "SYSCALL_STATE_VALUE_ENCODE: u32 = 0x01_0036"),
            ("dispatch", "SYSCALL_STATE_VALUE_DECODE: u32 = 0x01_0036", "SYSCALL_STATE_VALUE_DECODE: u32 = 0x01_0035"),
            ("dispatch", "self.codec_host.syscall(forwarded, vm)", "self.default.syscall(forwarded, vm)"),
        )

    def test_earlier_arm_in_the_checkout(self):
        # Exercise selection of the audited regions as well as their digests.
        codec = self.iroha / "crates/ivm/src/core_host.rs"
        read = Path.read_text
        arm = "            syscalls::SYSCALL_BUILD_PATH_KEY_NORITO => {"
        changed = read(codec).replace(arm, "            0x56 => Ok(0),\n" + arm)
        self.assertIn(arm, changed)

        def altered(path, *args, **kwargs):
            return changed if path == codec else read(path, *args, **kwargs)

        with patch.object(Path, "read_text", altered):
            with self.assertRaisesRegex(ValueError, "dispatch"):
                proof.check(proof.sources(self.iroha))

    def test_relative_path_and_declared_name(self):
        self.reject(
            ("relative", "vm.public_register(10)?, PointerType::Name", "vm.public_register(11)?, PointerType::Name"),
            ("relative", "vm.public_register(11)?, PointerType::NoritoBytes", "vm.public_register(11)?, PointerType::Blob"),
            ("relative", "&base_name, key_tlv.payload", "&base_name, base_tlv.payload"),
            ("relative", "encode_canonical_norito(&path_name)", "encode_canonical_norito(&base_name)"),
            ("relative", "vm.write_register(10, p)?;", "vm.write_register(11, p)?;"),
            ("relative", "canonical_state_map_path(&base, &key)?.as_ref() != path.as_ref()", "false"),
            ("relative", "STATE_MAP_MAX_KEY_BYTES: usize = 4 * 1024", "STATE_MAP_MAX_KEY_BYTES: usize = 1"),
            ("paths", "path.push_str(base);", 'path.push_str("sc/"); path.push_str(base);'),
            ("paths", "path.push('/');", "path.push('.');"),
            ("paths", "hex::encode(key)", "hex::encode_upper(key)"),
            ("key", "record.schema_hash != expected_hash", "false"),
        )

    def test_dynamic_path_frame(self):
        self.reject(
            ("text", "iroha_data_model::state_path::model::StatePath", "iroha_data_model::name::Name"),
            ("text", "write_len_with_flags(writer, len, effective_layout_flags())?", "writer.write_all(&len.to_le_bytes())?"),
            ("text", "value >>= 7;", "value >>= 8;"),
            ("text", "byte | 0x80", "byte"),
            ("text", "COMPACT_LEN: u8 = 0x02", "COMPACT_LEN: u8 = 0x00"),
            ("frame", "w.write_all(&self.schema)?;", ""),
            ("frame", "self.length.to_le_bytes()", "self.length.to_be_bytes()"),
            ("frame", "self.checksum.to_le_bytes()", "0u64.to_le_bytes()"),
            ("frame", "verify_exact_frame_with_layout_code(slot.value()?, bytes, layout_code)", "Ok(())"),
        )

    def test_scoped_reads_and_staged_updates(self):
        self.reject(
            ("core", "context.contract_address.to_string()", "String::new()"),
            ("core", 'Some(format!("sc/{digest}/"))', 'Some(format!("sc/{digest}"))'),
            ("core", "self.durable_state_overlay.get(&key)", "None"),
            ("core", "vm.write_register(10, 0)?;", "vm.write_register(10, 1)?;"),
            ("core", "let val_ptr = vm.public_register(11)?;", "let val_ptr = vm.public_register(10)?;"),
            ("core", "let stored = val_tlv.payload.to_vec();", "let stored = Vec::new();"),
            ("core", "self.stage_durable_state_update(key, Some(stored));", "self.stage_durable_state_update(key, None);"),
            ("access", "vm, pointer, PointerType::NoritoBytes", "vm, pointer, PointerType::Name"),
            ("access", "ivm::host::validate_declared_state_path(vm, &path)?;", ""),
            ("access", "env.extend_from_slice(stored);", ""),
            ("access", "Hash::new(stored)", "Hash::new(&env)"),
            ("access", "vm.write_register(10, p)?;", "vm.write_register(10, 0)?;"),
        )

    def test_typed_record_and_word_table(self):
        self.reject(
            ("record", '*b"KRV1"', '*b"KRV2"'),
            ("record", '*b"KSV1"', '*b"KSV2"'),
            ("values", "record.schema_hash != state_value_schema_hash_v1(schema_payload)", "false"),
            ("values", "validate_state_atom_stream(policy, schema, &record.atoms)?;", ""),
            ("tables", "decode_schema(vm, vm.public_register(10)?", "decode_schema(vm, vm.public_register(11)?"),
            ("tables", "vm.public_register(12)?", "vm.public_register(13)?"),
            ("tables", "!address.is_multiple_of(8)", "false"),
            ("tables", "u64::from_le_bytes(*chunk)", "u64::from_be_bytes(*chunk)"),
            ("tables", "StateValueAtomV1::Pointer(envelope.to_vec())", "StateValueAtomV1::Pointer(tlv.payload.to_vec())"),
            ("tables", "encode_tlv(PointerType::NoritoBytes, &payload)", "encode_tlv(PointerType::Blob, &payload)"),
            ("tables", "if record_pointer == 0", "if false"),
            ("tables", "vm.alloc_encoded_host_tlv(envelope)?", "0"),
            ("tables", "table.push(0);", ""),
            ("tables", "table.extend_from_slice(&word.to_le_bytes());", "table.extend_from_slice(&word.to_be_bytes());"),
            ("tables", "encode_tlv(PointerType::Blob, &table)", "encode_tlv(PointerType::NoritoBytes, &table)"),
        )


if __name__ == "__main__":
    unittest.main()
