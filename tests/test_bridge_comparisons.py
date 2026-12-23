# SPDX-License-Identifier: Apache-2.0
"""Offline drift controls for native C10 bridge comparison services."""
import os
from pathlib import Path
import sys
import unittest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
import check_bridge_comparisons as proof


class BridgeComparisons(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        configured = os.environ.get("SORASWAP_IROHA_ROOT")
        iroha = Path(configured) if configured else next(
            (p / "iroha" for p in ROOT.parents if (p / "iroha/Cargo.toml").is_file()), None)
        if iroha is None:
            raise unittest.SkipTest("native comparison checks require an Iroha checkout")
        cls.src = proof.sources(iroha)
        proof.check(cls.src)

    def reject(self, *changes):
        for key, old, new in changes:
            with self.subTest(source=key, changed=old):
                self.assertTrue(old in self.src[key], f"missing {key} mutation site {old!r}")
                with self.assertRaises(ValueError):
                    proof.check({**self.src, key: self.src[key].replace(old, new)})

    def test_dispatch_and_registers(self):
        self.reject(
            ("ids", "SYSCALL_INT_EQ: u32 = 0x01_010A", "SYSCALL_INT_EQ: u32 = 0x01_010B"),
            ("ids", "SYSCALL_TLV_EQ: u32 = 0x5F", "SYSCALL_TLV_EQ: u32 = 0x5E"),
            ("ids", "SYSCALL_INPUT_PUBLISH_TLV: u32 = 0xE0", "SYSCALL_INPUT_PUBLISH_TLV: u32 = 0xE1"),
            ("core", "self.codec_host.syscall(forwarded, vm)", "self.default.syscall(forwarded, vm)"),
            ("core", "self.default.syscall(forwarded, vm)", "self.codec_host.syscall(forwarded, vm)"),
            ("core", "| ivm::syscalls::SYSCALL_TLV_EQ", ""),
            ("codec", "return vm.execute_numeric(number);", "return Ok(0);"),
            ("codec", "syscalls::SYSCALL_TLV_EQ => {",
             "0x5f => Ok(0),\n            syscalls::SYSCALL_TLV_EQ => {"),
            ("context", "self.set_register(index, value)", "self.set_register(11, value)"),
            ("quote", "self.ensure_public_register(index)?;", ""),
            ("abi", "NUMERIC_RESULT_REGISTER: usize = 10", "NUMERIC_RESULT_REGISTER: usize = 11"),
        )

    def test_int_operands_and_boolean_result(self):
        self.reject(
            ("integer", "let rhs = decode_int_register(vm, 11)?;", "let rhs = decode_int_register(vm, 10)?;"),
            ("integer", "ordering == Ordering::Equal", "ordering != Ordering::Equal"),
            ("integer", "u64::from(value));", "u64::from(value));\n    vm.set_register(11, 0);"),
            ("integer", "    Ok(0)\n}\nfn comparison",
             "    vm.set_register(10, 1);\n    Ok(0)\n}\nfn comparison"),
            ("tlv", "pointer, PointerType::Int, MAX_INT_FRAME_BYTES_V1",
             "pointer, PointerType::Decimal, MAX_INT_FRAME_BYTES_V1"),
            ("tlv", "pointer_type != expected", "false"),
            ("tlv", "header[2] != 1", "header[2] != 2"),
            ("tlv", "iroha_crypto::Hash::new(frame).as_ref() != supplied_hash", "false"),
            ("frame", "frame[6..22] != schema", "false"),
            ("frame", "value.to_twos_bytes() != payload", "false"),
            ("big", "InnerBigInt::from_signed_bytes_le(bytes)", "InnerBigInt::from_signed_bytes_be(bytes)"),
            ("big", "if self.inner.is_zero() {\n            Vec::new()",
             "if self.inner.is_zero() {\n            vec![0]"),
        )

    def test_null_alias_and_distinct_pointer_equality(self):
        self.reject(
            ("codec", "ptr1 == 0 && ptr2 == 0", "ptr1 == 0 || ptr2 == 0"),
            ("codec", "let right_len = vm.public_tlv(ptr2)?.payload.len();", "let right_len = 0;"),
            ("codec", "let tlv1 = vm.public_tlv(ptr1)?;", "let tlv1 = vm.public_tlv(ptr2)?;"),
            ("codec", "if ptr1 == ptr2 {", "if ptr1 != ptr2 {"),
            ("codec", "tlv1.type_id == tlv2.type_id", "true"),
            ("codec", "tlv1.version == tlv2.version", "true"),
            ("codec", "tlv1.payload == tlv2.payload", "true"),
            ("codec", "vm.write_register(10, if eq", "vm.write_register(11, if eq"),
            ("pointer", "AccountId = 0x0001", "AccountId = 0x0002"),
            ("pointer", "if expected_hash != computed", "if false"),
            ("vm", "if in_code || in_heap || in_input", "if true"),
            ("vm", "self.ensure_public_memory(ptr, total)?;", ""),
        )

    def test_publication_alias_and_copy(self):
        self.reject(
            ("publish", "let source = vm.public_register(10)?;", "let source = vm.public_register(11)?;"),
            ("publish", "if source == 0", "if source == 1"),
            ("publish", "source >= crate::memory::Memory::HEAP_START",
             "source > crate::memory::Memory::HEAP_START"),
            ("publish", "vm.public_tlv(source)?", "vm.public_tlv(0)?"),
            ("publish", "vm.write_register(10, destination)?;", "vm.write_register(10, source)?;"),
            ("default", "vm.is_validated_literal_pointer(address).then_some(address)", "Some(address)"),
            ("default", "vm.clone_tlv(pointer)", "vm.clone_tlv(0)"),
            ("vm", "out.extend_from_slice(tlv.payload);", ""),
            ("vm", "self.memory.preload_input(off, tlv)?;", ""),
            ("vm", "self.store_bytes(addr, tlv)?;", ""),
            ("memory", "HEAP_START: u64 = 0x0010_0000", "HEAP_START: u64 = 0x0011_0000"),
        )


if __name__ == "__main__":
    unittest.main()
