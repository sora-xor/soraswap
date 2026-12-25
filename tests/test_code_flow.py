# SPDX-License-Identifier: Apache-2.0
"""Check the instruction proof with miniature baseline images and source plans."""
import os
from pathlib import Path
from struct import pack
import sys
from types import SimpleNamespace
import unittest
from unittest.mock import patch

from lean_test_support import build_lean_modules
from test_code_header import artifact

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
import check_code_flow as flow
from check_asset_access import Function, check_bundle
from verify_contract_proofs import Images

RET = 0x48000100
TRANSFER = 0x6000002C
CALL = 0x600000A9
ABORT = 0x60000004
PRIVATE = 0x600000FD
HALT = 0x49000000
POOL = "dlmm.dlmm_pool"
ROUTER = "dlmm.dlmm_router"


def code(*words):
    return artifact(pack(f"<{len(words)}I", *words))


def projection(pool, router):
    nodes = {POOL + ".main": Function("kotoage", "assetOps", ["transfer"], []),
             ROUTER + ".main": Function("kotoage", "assetOps", [], [POOL + ".main"])}
    images = Images({k: {"artifact_hex": data.hex()} for k, data in ((ROUTER, router), (POOL, pool))},
                    {POOL: [], ROUTER: [POOL]})
    snap = SimpleNamespace(origins=lambda: {"burn": [], "mint": [], "register": [],
                                            "transfer": sorted(nodes)})
    return flow.projection(images, snap, nodes, sorted(nodes))[0]


class RuntimeReview(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        explicit = os.environ.get("SORASWAP_IROHA_ROOT")
        cls.root = Path(explicit) if explicit else next(
            (p / "iroha" for p in ROOT.parents if (p / "iroha/crates/ivm_abi/src/metadata.rs").is_file()), None)
        if cls.root is None:
            raise unittest.SkipTest("no adjacent Iroha workspace")
        flow.review(cls.root)

    def check_edits(self, file, edits):
        # Change the actual Rust inputs in memory so these tests also check
        # extraction and inclusion in review(), without touching the checkout.
        path = self.root / "crates" / file
        original = path.read_text()
        read = Path.read_text
        for section, before, after in edits:
            with self.subTest(file=file, before=before):
                self.assertIn(before, original)
                changed = original.replace(before, after, 1)
                self.assertNotEqual(changed, original)

                def edited(p, *args, **kwargs):
                    return changed if p == path else read(p, *args, **kwargs)

                with patch.object(Path, "read_text", edited):
                    if section is None:
                        flow.review(self.root)
                    else:
                        with self.assertRaisesRegex(ValueError, f"review Iroha C10.*{section}"):
                            flow.review(self.root)

    def test_ivm_prepared_byte_pcs(self):
        self.check_edits("ivm/src/contract_artifact.rs", [
            ("ivm_fetch", ".checked_sub(verified.header_len)", ".checked_sub(0)"),
        ])
        self.check_edits("ivm/src/prepared.rs", [
            ("ivm_fetch", ".checked_sub(parts.header_len)", ".checked_sub(0)"),
        ])
        self.check_edits("ivm/src/ivm.rs", [
            ("ivm_fetch", "const WIDE_INSTRUCTION_LEN: u64 = 4;", "const WIDE_INSTRUCTION_LEN: u64 = 8;"),
            ("ivm_fetch", "let expected_word = u32::from_le_bytes", "let expected_word = u32::from_be_bytes"),
            ("ivm_fetch", "let offset = pc - self.first_pc;", "let offset = pc;"),
            ("ivm_fetch", "if !offset.is_multiple_of(WIDE_INSTRUCTION_LEN)", "if false"),
            ("ivm_entry", "strict_return_integrity: true,", "strict_return_integrity: false,"),
            ("ivm_entry", "self.pc_alignment = self.pc & 0b11;", "self.pc_alignment = 0;"),
        ])
        self.check_edits("ivm/src/memory.rs", [
            ("ivm_entry", "pub const HEAP_START: u64 = 0x0010_0000;", "pub const HEAP_START: u64 = u64::MAX;"),
            ("ivm_entry", "self.set_code_length(len as u64);", "self.set_code_length(0);"),
        ])
        self.check_edits("iroha_core/src/executor.rs", [
            ("ivm_entry", "runtime.set_program_counter(entrypoint_pc)", "runtime.set_program_counter(0)"),
        ])
        self.check_edits("ivm/src/call_runtime.rs", [
            ("ivm_entry", ".checked_sub(self.program_prefix_len)", ".checked_sub(0)"),
        ])

    def test_ivm_registers_and_dispatch(self):
        self.check_edits("ivm/src/registers.rs", [
            ("ivm_registers", "let gpr = [0u64; REGISTER_COUNT];", "let gpr = [1u64; REGISTER_COUNT];"),
            ("ivm_registers", "self.gpr = [0; REGISTER_COUNT];", "self.gpr = [1; REGISTER_COUNT];"),
            ("ivm_registers", "let val = self.gpr[idx];", "let val = self.gpr[0];"),
            ("ivm_registers", "if idx != 0 {\n            self.gpr[idx] = value;", "self.gpr[idx] = value; {"),
            ("ivm_registers", "if idx != 0 {\n            self.tags[idx] = value;", "self.tags[idx] = value; {"),
        ])
        self.check_edits("ivm/src/ivm.rs", [
            ("ivm_dispatch", "if unlikely(self.pc == self.memory.code_len())", "if false"),
            ("ivm_dispatch", "let number = instruction::wide::syscall_number(instr);",
             "let number = instruction::wide::syscall_number(instr) & 0xffff;"),
            ("ivm_dispatch", "self.pc = self.pc.wrapping_add(length);", "self.pc = self.pc.wrapping_add(8);"),
            ("ivm_dispatch", "self.call_result_word_count()?;", "let _ = self.call_result_word_count();"),
            (None, "pub fn trace_pcs(&self) -> &[u64] {", "pub fn trace_pcs(&self) -> &[u64] { // diagnostic"),
        ])

    def test_ivm_branches_and_calls(self):
        self.check_edits("ivm/src/ivm.rs", [
            ("ivm_control", "let taken = a == b;", "let taken = a != b;"),
            ("ivm_control", "let taken = a != b;", "let taken = a == b;"),
            ("ivm_control", "let byte_off = offset as i64 * 4;", "let byte_off = offset as i64;"),
            ("ivm_control", "i64::from(instruction::wide::jal_offset(instr))",
             "i64::from(instruction::wide::imm24(instr))"),
            ("ivm_control", "if rd != 0 && rd != 1 {", "if rd != 0 && rd != 2 {"),
            ("ivm_control", "self.push_contract_return(return_pc);", "self.push_contract_return(self.pc);"),
            ("ivm_control", "self.registers.set_observed(register_observer, 1, return_pc);",
             "self.registers.set_observed(register_observer, 1, self.pc);"),
            ("ivm_control", "instruction::wide::control::HALT => {\n                        if self.strict_return_integrity",
             "instruction::wide::control::HALT => {\n                        if false"),
        ])

    def test_ivm_strict_returns(self):
        self.check_edits("ivm/src/ivm.rs", [
            ("ivm_control", "!(rd == 0 && rs == 1 && imm == 0)", "!(rd == 0 && rs == 1)"),
            ("ivm_control", "((raw_target.wrapping_sub(self.pc_alignment)) & !3) | self.pc_alignment",
             "raw_target & !3"),
            ("ivm_control", "if target != expected {", "if false {"),
            ("ivm_control", "if self.contract_outer_return_pc != Some(target) {", "if false {"),
            ("ivm_control", "self.contract_return_stack.pop();", "self.contract_return_stack.clear();"),
        ])
        self.check_edits("ivm/src/contract_return_stack.rs", [
            ("ivm_returns", "values.as_slice().last().copied()?", "values.as_slice().first().copied()?"),
        ])
        self.check_edits("ivm/src/call_runtime.rs", [
            ("ivm_returns", "self.registers.set(1, self.memory.code_len());", "self.registers.set(1, 0);"),
            ("ivm_returns", "if self.registers.get(11) != layout.frame.result_words as u64", "if false"),
        ])
        self.check_edits("ivm/src/call_frame.rs", [
            ("ivm_returns", "|| !frame.results.initialized(returned)", "|| false"),
        ])

    def test_ivm_initialization_bitmap(self):
        self.check_edits("ivm/src/call_frame.rs", [
            ("ivm_bitmap", "match start.checked_add(bytes)", "match Some(start.wrapping_add(bytes))"),
            ("ivm_bitmap", "(words == 0 && start != 0)", "false"),
            ("ivm_bitmap", "other.end <= self.end", "other.end < self.end"),
            ("ivm_bitmap", "Ok(bytes.div_ceil(8))", "Ok(bytes / 8)"),
            ("ivm_bitmap", "ExecutionBuffer::zeroed(bytes, lease)", "ExecutionBuffer::zeroed(0, lease)"),
            ("ivm_bitmap", "range.start - self.region.start", "range.start"),
            ("ivm_bitmap", "(8 - shift).min(bits.end - next)", "8 - shift"),
            ("ivm_bitmap", "(u8::MAX >> (8 - width)) << shift", "u8::MAX"),
            ("ivm_bitmap", "next += width;", "next += 8;"),
            ("ivm_bitmap", "self.bits[byte] |= mask;", "self.bits[byte] = mask;"),
            ("ivm_bitmap", "self.bits[byte] & mask == mask", "self.bits[byte] & mask != 0"),
            # The allocation refusal switch is a test hook outside ordinary execution.
            (None, "refuse.replace(false)", "refuse.replace(true)"),
        ])

    def test_ivm_frame_ownership(self):
        self.check_edits("ivm_abi/src/call.rs", [
            ("ivm_frames", "CALL_WORD_BYTES_V1: usize = 8;", "CALL_WORD_BYTES_V1: usize = 4;"),
        ])
        self.check_edits("iroha_data_model/src/smart_contract/entrypoint.rs", [
            ("ivm_frames", "MAX_ENTRYPOINT_ARGUMENT_WORDS: usize = 8192;",
             "MAX_ENTRYPOINT_ARGUMENT_WORDS: usize = 8193;"),
        ])
        self.check_edits("ivm/src/call_runtime/layouts.rs", [
            ("ivm_frames", "frame_bytes: callable.frame_bytes,", "frame_bytes: 0,"),
        ])
        self.check_edits("ivm/src/call_frame.rs", [
            ("ivm_frames", "self.frame_bytes.is_multiple_of(16)", "self.frame_bytes.is_multiple_of(8)"),
            ("ivm_frames", "if arguments.overlaps(results)", "if false"),
            ("ivm_frames", "|| descriptor.stack.overlaps(descriptor.results)", "|| false"),
            ("ivm_frames", "if stack_pointer != parent.stack.region.start", "if false"),
            ("ivm_frames", "!parent.stack.initialized(descriptor.arguments)",
             "!parent.stack.region.contains(descriptor.arguments)"),
            ("ivm_frames", "!parent.stack.region.contains(descriptor.results)", "false"),
            ("ivm_frames", "InitializedRegion::new(results, lease.as_mut())",
             "InitializedRegion::new(arguments, lease.as_mut())"),
        ])

    def test_ivm_frame_access(self):
        self.check_edits("ivm/src/call_frame.rs", [
            ("ivm_access", "!read || frame.stack.initialized(range)", "true"),
            ("ivm_access", "read && !write", "read || write"),
            ("ivm_access", "write && !read", "write || read"),
            ("ivm_access", "!self.frames.iter().any(|ancestor|", "!self.frames.iter().rev().take(1).any(|ancestor|"),
            ("ivm_access", "&& range.end <= Memory::STACK_START", "&& true"),
            ("ivm_access", "frame.results.record_write(range);", "frame.results.record_write(frame.results.region);"),
        ])
        self.check_edits("ivm/src/memory.rs", [
            ("ivm_access", ".check_access(addr, u64::from(size), required)?", ".check_access(addr, 0, required)?"),
            ("ivm_access", "self.check_perm(addr, N as u32, Perm::READ)?;", ""),
            ("ivm_access", "self.checked_region_bounds_for(addr, len, Perm::WRITE)?",
             "self.checked_region_bounds_for(addr, len, Perm::READ)?"),
            ("ivm_access", ".record_write(tracking.range.addr, tracking.range.len);",
             ".record_write(tracking.range.addr, 8);"),
        ])
        self.check_edits("ivm/src/ivm.rs", [
            ("ivm_access", "self.memory.store_u64(addr, value)?;", "self.memory.store_u64(addr, 0)?;"),
        ])

    def test_ivm_output_reset(self):
        self.check_edits("ivm/src/ivm.rs", [
            ("ivm_output_reset", "self.memory.load_code(image.code_region)?;\n        self.memory.clear_output()?;",
             "self.memory.load_code(image.code_region)?;"),
        ])
        self.check_edits("ivm/src/memory.rs", [
            ("ivm_output_reset", "self.output_cursor == 0 && self.data[start..end]", "self.output_cursor == 0 || self.data[start..end]"),
            ("ivm_output_reset", "self.data[start..end].fill(0);\n        self.output_cursor = 0;", "self.output_cursor = 0;"),
            ("ivm_output_reset", "self.output_cursor = 0;\n        self.update_merkle(start, end - start);", "self.output_cursor = 1;"),
        ])

    def test_ivm_private_scrub(self):
        self.check_edits("ivm/src/execution_memory_recorder/private_scrub.rs", [
            ("ivm_scrub", "if !inner.started", "if false"),
            ("ivm_scrub", "if bytes > inner.capacity", "if bytes >= inner.capacity"),
            ("ivm_scrub", ".checked_add(count)", ".checked_add(0)"),
            ("ivm_scrub", "after: 0,", "after: 1,"),
        ])
        self.check_edits("ivm/src/memory.rs", [
            ("ivm_scrub", "self.with_locked_log(&logs.writes, WriteLog::clear);", ""),
            ("ivm_scrub", "!self.heap_contains_data && self.heap_alloc == 0", "!self.heap_contains_data"),
        ])
        self.check_edits("ivm/src/ivm/register_logging.rs", [
            ("ivm_scrub", "self.trace_log.scrub();", ""),
        ])
        self.check_edits("ivm/src/ivm.rs", [
            ("ivm_scrub", "self.program_image_valid = true;\n        Ok(())\n    }\n    fn ensure_complete_program_image",
             "Ok(())\n    }\n    fn ensure_complete_program_image"),
        ])

    def test_ivm_tag_queries(self):
        self.check_edits("ivm/src/private_memory_ranges.rs", [
            ("ivm_nested_public", "count.saturating_add(end.min(range.end)", "count.saturating_add(end.max(range.end)"),
            ("ivm_nested_public", "*start < range.end && *end > range.start", "*start <= range.end && *end > range.start"),
        ])
        self.check_edits("ivm/src/ivm.rs", [
            ("ivm_results", "count if count == len =>", "count if count > len =>"),
            ("ivm_results", "addr < Memory::STACK_START || end > self.memory.stack_top()",
             "addr <= Memory::STACK_START || end > self.memory.stack_top()"),
            ("ivm_results", ".intersects(Self::memory_privacy_range(addr, len)?)",
             ".intersects(Self::memory_privacy_range(addr, 1)?)"),
            ("ivm_tags", ".any(|&register| self.registers.tag(register))",
             ".all(|&register| self.registers.tag(register))"),
            ("ivm_spills", ".then(|| self.registers.tag(rs1) || self.registers.tag(rs2))",
             ".then(|| self.registers.tag(rs1) && self.registers.tag(rs2))"),
            ("ivm_spills", "Some(self.registers.tag(rs))", "Some(self.registers.tag(1))"),
            ("ivm_spills", ".try_prepare_update(&range, self.zk_mode && private)",
             ".try_prepare_update(&range, private)"),
            ("ivm_spills", ".apply_prepared_update(range, self.zk_mode && private)",
             ".apply_prepared_update(range, private)"),
        ])

    def test_ivm_tag_transfers(self):
        self.check_edits("ivm/src/registers.rs", [
            ("ivm_registers", "self.gpr[idx] = value;", "self.gpr[idx] = 1;"),
            ("ivm_registers", "self.tags[idx] = value;", "self.tags[idx] = !value;"),
        ])
        self.check_edits("ivm/src/ivm.rs", [
            ("ivm_spills", "let tag = self.zk_join_tags(rs1, rs2);", "let tag = self.zk_join_tags(rs2, rs2);"),
            ("ivm_spills", "let tag = self.zk_unary_tag(rs1);", "let tag = self.zk_unary_tag(rd);"),
            ("ivm_literals", "self.registers\n                                .set_tag_observed(register_observer, rd, false);",
             "self.registers.set_tag_observed(register_observer, rd, true);"),
            ("ivm_control", "self.registers.tag(rs) || self.registers.tag(rt)",
             "self.registers.tag(rs) && self.registers.tag(rt)"),
            ("ivm_access", "self.memory_load_privacy_tag(addr, 8)?;", "self.memory_load_privacy_tag(addr, 4)?;"),
            ("ivm_access", "let tag = self.zk_mode && self.registers.tag(rs);",
             "let tag = self.zk_mode && self.registers.tag(base);"),
            ("ivm_tags", "self.record_memory_store_privacy(addr, bytes.len() as u64, false);",
             "self.record_memory_store_privacy(addr, 8, false);"),
            ("ivm_tags", "self.ensure_public_memory(addr, out.len() as u64)?;",
             "self.ensure_public_memory(addr, 8)?;"),
        ])
        self.check_edits("ivm/src/memory.rs", [
            ("ivm_tags", "self.data[addr as usize] = value;", "self.data[addr as usize] = 1;"),
        ])

    def test_ivm_private_input(self):
        self.check_edits("ivm_abi/src/syscalls.rs", [
            # Swap two declared codes so the complete ID set survives the
            # inventory check and the source fingerprint is exercised.
            ("ivm_tags", "SYSCALL_GET_PRIVATE_INPUT: u32 = 0xFD;\npub const SYSCALL_COMMIT_OUTPUT: u32 = 0xFE;",
             "SYSCALL_GET_PRIVATE_INPUT: u32 = 0xFE;\npub const SYSCALL_COMMIT_OUTPUT: u32 = 0xFD;"),
        ])
        self.check_edits("ivm/spec/syscalls.toml", [
            ("ivm_tags", "r10=index:u64, r11=PrivateInputKindV1", "r10=index:u64, r12=PrivateInputKindV1"),
        ])
        self.check_edits("ivm/src/gas.rs", [
            ("ivm_tags", "HOST_PRIVATE_INPUT_GAS: u64 = 2_048;", "HOST_PRIVATE_INPUT_GAS: u64 = 2_049;"),
        ])
        self.check_edits("ivm/src/host.rs", [
            ("ivm_tags", "SYSCALL_GET_PRIVATE_INPUT => GET_PRIVATE_INPUT_GAS,", "SYSCALL_GET_PRIVATE_INPUT => 1,"),
            ("ivm_tags", "vm.install_selected_private_input(&self.private_inputs)?;",
             "vm.install_selected_private_input(&[])?;"),
        ])
        self.check_edits("ivm/src/host/syscall_context.rs", [
            ("ivm_tags", "PrivateInputKindV1::from_tag(self.register(11))",
             "PrivateInputKindV1::from_tag(self.register(10))"),
            ("ivm_tags", ".and_then(|index| records.get(index))", ".and_then(|index| records.get(index + 1))"),
            ("ivm_tags", "self.alloc_host_private_tlv(&value.envelope)?;", "self.alloc_host_private_tlv(&[])?;"),
        ])
        self.check_edits("ivm/src/ivm.rs", [
            ("ivm_tags", "SYSCALL_ARGS_2: &[usize] = &[10, 11];", "SYSCALL_ARGS_2: &[usize] = &[10, 12];"),
            ("ivm_tags", "self.preflight_memory_store_privacy(address, len, true)?;",
             "self.preflight_memory_store_privacy(address, 1, true)?;"),
            ("ivm_tags", "self.record_memory_store_privacy(address, len, true);",
             "self.record_memory_store_privacy(address, 1, true);"),
            ("ivm_nested_public", "self.registers.set_tag(10, true);", "self.registers.set_tag(11, true);"),
        ])

    def test_ivm_private_transport(self):
        self.check_edits("ivm_abi/src/private_input.rs", [
            ("ivm_private_transport", "MAX_PRIVATE_INPUTS_V1: usize = 64;", "MAX_PRIVATE_INPUTS_V1: usize = 65;"),
            ("ivm_private_transport", "MAX_PRIVATE_INPUT_RECORD_BYTES_V1: usize = 512;",
             "MAX_PRIVATE_INPUT_RECORD_BYTES_V1: usize = 513;"),
            ("ivm_private_transport", "MAX_PRIVATE_INPUTS_V1 * MAX_PRIVATE_INPUT_RECORD_BYTES_V1;", "65536;"),
        ])
        self.check_edits("ivm/src/host.rs", [
            ("ivm_private_transport", "Self::with_encoded_private_inputs(private_inputs)", "Ok(Self::new())"),
            ("ivm_private_transport", "inputs: Vec<Vec<u8>>) -> Result<Self, VMError> {\n"
             "        if inputs.len() > MAX_PRIVATE_INPUTS_V1 {",
             "inputs: Vec<Vec<u8>>) -> Result<Self, VMError> {\n        if false {"),
            ("ivm_private_transport", "if record.len() > MAX_PRIVATE_INPUT_RECORD_BYTES_V1", "if false"),
            ("ivm_private_transport", ".checked_add(record.len())", ".checked_add(0)"),
            ("ivm_private_transport", "if aggregate_bytes > MAX_PRIVATE_INPUT_TRANSPORT_BYTES_V1", "if false"),
            ("ivm_private_transport", "host.private_inputs = inputs;", "host.private_inputs.clear();"),
        ])

    def test_ivm_private_quote(self):
        self.check_edits("ivm_abi/src/syscalls.rs", [
            ("ivm_private_quote", "| SYSCALL_GET_PRIVATE_INPUT\n", "| SYSCALL_EXIT\n"),
            ("ivm_private_quote", "        SYSCALL_JSON_GET_JSON\n", "        SYSCALL_GET_PRIVATE_INPUT\n"),
        ])
        self.check_edits("ivm/src/host.rs", [
            ("ivm_private_quote", "| syscalls::SYSCALL_GET_PRIVATE_INPUT\n", "| syscalls::SYSCALL_EXIT\n"),
            ("ivm_private_quote", "syscalls::SYSCALL_DEBUG_PRINT | syscalls::SYSCALL_EXIT | syscalls::SYSCALL_ABORT",
             "syscalls::SYSCALL_GET_PRIVATE_INPUT"),
            ("ivm_private_quote", "if let Some(quote) = vm.common_syscall_gas_quote(number)? {",
             "if let Some(quote) = Some(0) {"),
            ("ivm_private_quote", "Ok(quote)\n    }\n    fn syscall(", "Ok(0)\n    }\n    fn syscall("),
            ("ivm_private_quote", "require_host_syscall_metering_spec(vm.quote().syscall_policy(), number)?;",
             "return Ok(0);"),
        ])
        self.check_edits("ivm/src/host/syscall_quote.rs", [
            ("ivm_private_quote", "super::common_syscall_gas_quote(number, self.vm)", "Ok(Some(0))"),
            ("ivm_private_quote", "crate::core_host::CoreHost::codec_gas_quote(number, self.vm)", "Ok(Some(0))"),
            ("ivm_private_quote", "crate::core_host::CoreHost::schema_gas_quote(number, self.vm)", "Ok(Some(0))"),
        ])
        self.check_edits("ivm/src/core_host.rs", [
            ("ivm_private_quote", "syscalls::SYSCALL_JSON_ENCODE => {", "syscalls::SYSCALL_GET_PRIVATE_INPUT => {"),
            ("ivm_private_quote", "syscalls::SYSCALL_SCHEMA_ENCODE => (PointerType::Json, true),",
             "syscalls::SYSCALL_GET_PRIVATE_INPUT => (PointerType::Json, true),"),
        ])

    def test_ivm_private_padding(self):
        self.check_edits("ivm/src/gas.rs", [
            ("ivm_private_padding", "wide::system::SCALL => Some(5)", "wide::system::SCALL => Some(0)"),
            ("ivm_private_padding", "wide::control::HALT => Some(0)", "wide::control::HALT => Some(1)"),
        ])
        self.check_edits("ivm/src/ivm.rs", [
            ("ivm_private_padding", "self.max_cycles - self.cycles", "0"),
            ("ivm_private_padding", "self.cycles = self.max_cycles;", "self.cycles = 0;"),
            ("ivm_private_padding", "self.gas_remaining < remaining", "self.gas_remaining <= remaining"),
            ("ivm_private_padding", "self.gas_remaining -= remaining;", "self.gas_remaining -= 0;"),
        ])

    def test_ivm_private_selector_and_debit(self):
        self.check_edits("ivm/src/ivm.rs", [
            ("ivm_nested_public", "self.syscall_argument_references_private_memory(self.registers.get(register))",
             "false"),
            ("ivm_nested_public", "u32::from_be_bytes([header[3], header[4], header[5], header[6]]) as u64", "0"),
            ("ivm_nested_public", "self.memory.inspect_region(value, total).is_ok()", "false"),
            ("ivm_nested_quote", "recorder.gas_debit(self.gas_remaining, gas)?;\n        }\n"
             "        self.gas_remaining -= gas;", "recorder.gas_debit(self.gas_remaining, gas)?;\n        }"),
            ("ivm_nested_escrow", "self.validate_syscall_privacy(number)?;", ""),
            ("ivm_nested_escrow", "self.syscall_gas_reserve = quoted;", "self.syscall_gas_reserve = 0;"),
        ])

    def test_ivm_result_slots(self):
        self.check_edits("ivm/src/call_frame.rs", [
            ("ivm_results", "if !frame.results.initialized(range)", "if false"),
            ("ivm_results", "index.checked_mul(CALL_WORD_BYTES_V1 as u64)", "index.checked_mul(1)"),
            ("ivm_results", "if !table.contains(Region::new(address, CALL_WORD_BYTES_V1 as u64)?)", "if false"),
            ("ivm_returns", "parent.stack.record_write(returned);", ""),
            ("ivm_returns", "self.completed = Some(returned);", "self.completed = None;"),
        ])
        self.check_edits("ivm/src/memory.rs", [
            ("ivm_results", "self.call_frames.active_result_word(index)?", "self.call_frames.active_result_word(0)?"),
            ("ivm_results", "Ok((address, u64::from_le_bytes(bytes)))", "Ok((address, u64::from_be_bytes(bytes)))"),
        ])
        self.check_edits("ivm/src/call_runtime/values.rs", [
            ("ivm_results", "if owned != address {", "if false {"),
            ("ivm_results", "self.memory_load_privacy_tag(address, 8)? != role.is_private()", "false"),
        ])
        self.check_edits("ivm/src/call_runtime.rs", [
            ("ivm_results", "self.memory.call_frames.completed_result_word(index)?",
             "self.memory.call_frames.active_result_word(index)?"),
            ("ivm_results", "self.ensure_public_memory(address, 8)?;", ""),
        ])

    def test_ivm_stack_geometry(self):
        self.check_edits("iroha_core/src/smartcontracts/ivm/cache.rs", [
            ("ivm_stack", "stack_limit_for_gas(gas_limit),", "stack_limit_for_gas(0),"),
        ])
        self.check_edits("ivm/src/stack_policy.rs", [
            ("ivm_stack", "Self::V1 => 16,", "Self::V1 => 8,"),
            ("ivm_stack", "gas_limit.saturating_mul(self.bytes_per_gas())",
             "gas_limit.wrapping_mul(self.bytes_per_gas())"),
            ("ivm_stack", "bounded - bounded % alignment", "bounded"),
        ])
        self.check_edits("ivm/src/memory.rs", [
            ("ivm_stack", "!stack_limit.is_multiple_of(Self::STACK_ALIGNMENT)", "false"),
            ("ivm_frames", "Memory::STACK_START + self.stack_limit", "Memory::STACK_START + Self::STACK_SIZE"),
        ])
        self.check_edits("ivm/src/call_runtime.rs", [
            ("ivm_returns", "self.registers.set(31, self.memory.stack_top());", "self.registers.set(31, 0);"),
        ])

    def test_ivm_spill_operands(self):
        self.check_edits("ivm/src/ivm.rs", [
            ("ivm_spills", ".wrapping_add(imm) as u64;", ".wrapping_add(imm * 8) as u64;"),
            ("ivm_spills", ".wrapping_sub(self.registers.get_observed(register_observer, rs2))",
             ".wrapping_sub(self.registers.get_observed(register_observer, rd))"),
            ("ivm_spills", "range.start < Memory::STACK_START || range.end > self.memory.stack_top()", "false"),
            ("ivm_access", "let addr = (self.registers.get_observed(register_observer, base) as i64)",
             "let addr = (self.registers.get_observed(register_observer, rd) as i64)"),
            ("ivm_access", ".wrapping_add(imm) as u64;\n                        let value = u64::from_le_bytes(",
             ".wrapping_add(imm * 8) as u64;\n                        let value = u64::from_le_bytes("),
            ("ivm_access", "let value = u64::from_le_bytes(\n                            self.memory",
             "let value = u64::from_be_bytes(\n                            self.memory"),
            ("ivm_access", "let rs = instruction::wide::store_value(instr);", "let rs = base;"),
            ("ivm_access", "self.validate_memory_store_privacy(addr, 8, tag)?;", ""),
        ])
        self.check_edits("ivm/src/memory.rs", [
            ("ivm_access", "if unlikely(!addr.is_multiple_of(N as u64))", "if false"),
            ("ivm_access", "self.check_perm(addr, 8, Perm::WRITE)?;", "self.check_perm(addr, 4, Perm::WRITE)?;"),
            ("ivm_access", "self.checked_output_append_cursor(addr, 8)?;\n        let bytes = value.to_le_bytes();",
             "self.checked_output_append_cursor(addr, 8)?;\n        let bytes = value.to_be_bytes();"),
            ("ivm_spills", "if off < self.output_cursor {", "if false {"),
        ])

    def test_ivm_argument_plan(self):
        self.check_edits("ivm/src/argument_record.rs", [
            ("ivm_argument_plan", "self.canonical_bytes() != canonical_record",
             "self.canonical_bytes().len() != canonical_record.len()"),
            ("ivm_argument_plan", "self.schema_bytes() == canonical_schema",
             "self.schema_bytes().len() == canonical_schema.len()"),
            ("ivm_argument_plan", "record.schema_hash != entrypoint_argument_schema_hash_v1(schema_bytes)", "false"),
            ("ivm_argument_plan", "tlv.type_id != expected || !pointer_abi::is_type_allowed_for_policy",
             "!pointer_abi::is_type_allowed_for_policy"),
            ("ivm_argument_plan", "validate_pointer_atom(policy, *kind, envelope)?;", "();"),
            ("ivm_argument_plan", "decoded.push(DecodedArgument::Pointer(envelope.clone()));",
             "decoded.push(DecodedArgument::Pointer(Vec::new()));"),
            ("ivm_argument_plan", "for field in &schema.fields {\n        let mut node_index = 0;\n        plan_argument_atoms(",
             "for field in schema.fields.iter().rev() {\n        let mut node_index = 0;\n        plan_argument_atoms("),
            ("ivm_argument_plan", "roots.extend(planned_roots);", "roots.extend(planned_roots.into_iter().rev());"),
            ("ivm_argument_plan", "atom_index != record.atoms.len() || roots.len() != word_kinds.len()",
             "roots.len() != word_kinds.len()"),
        ])
        self.check_edits("ivm/src/ivm.rs", [
            ("ivm_argument_plan", "self.argument_decode_prepaid_gas == Some(gas)",
             "self.argument_decode_prepaid_gas.is_some()"),
        ])

    def test_ivm_argument_storage(self):
        self.check_edits("ivm/src/argument_record.rs", [
            ("ivm_argument_storage", "DecodedArgument::Pointer(envelope) => vm.alloc_encoded_host_tlv(envelope),",
             "DecodedArgument::Pointer(envelope) => Ok(0),"),
        ])
        self.check_edits("ivm/src/host/syscall_context.rs", [
            ("ivm_argument_storage", "self.alloc_host_tlv(envelope)", "self.alloc_host_tlv(&[])"),
        ])
        self.check_edits("ivm/src/ivm/input_cursor.rs", [
            ("ivm_argument_storage", "offset = (offset + total).next_multiple_of(8);", "offset += total;"),
        ])
        self.check_edits("ivm/src/ivm.rs", [
            ("ivm_argument_storage", "off += ALIGN - rem;", "off += rem;"),
            ("ivm_argument_storage", "self.input_bump_next = end;", "self.input_bump_next = off;"),
            ("ivm_argument_storage", "self.memory.preload_input(off, tlv)?;", "self.memory.preload_input(0, tlv)?;"),
            ("ivm_argument_storage", "self.store_bytes(addr, tlv)?;", "self.store_bytes(addr, &[])?;"),
            ("ivm_argument_storage", "if input_end <= Memory::INPUT_SIZE {", "if input_end < Memory::INPUT_SIZE {"),
            ("ivm_argument_storage", "input_cursor = input_end;", "input_cursor = input_start;"),
            ("ivm_argument_storage", ".checked_add(heap_length)", ".checked_add(0)"),
            ("ivm_argument_storage", ".checked_sub(reserved_heap_bytes)", ".checked_sub(0)"),
        ])
        self.check_edits("ivm/src/memory.rs", [
            ("ivm_argument_storage", "let start = (Memory::INPUT_START + offset) as usize;",
             "let start = Memory::INPUT_START as usize;"),
        ])

    def test_ivm_argument_read(self):
        self.check_edits("ivm/src/ivm.rs", [
            ("ivm_argument_read", "u32::from_be_bytes([hdr[3], hdr[4], hdr[5], hdr[6]])",
             "u32::from_le_bytes([hdr[3], hdr[4], hdr[5], hdr[6]])"),
            ("ivm_argument_read", "self.ensure_public_memory(ptr, total)?;", "self.ensure_public_memory(ptr, 7)?;"),
            ("ivm_argument_read", "self.ensure_owned_tlv_range(ptr, total)?;", "self.ensure_owned_tlv_range(ptr, 7)?;"),
            ("ivm_argument_read", "if in_code || in_heap || in_input {", "if in_code || in_input {"),
        ])
        self.check_edits("ivm/src/call_runtime.rs", [
            ("ivm_argument_read", "let tlv = self.validate_tlv(word)?;", "let tlv = self.validate_tlv(0)?;"),
            ("ivm_argument_read", "tlv.type_id as u16 != expected", "tlv.type_id as u16 == expected"),
            ("ivm_argument_read", "crate::argument_record::validate_pointer_payload(kind, tlv.payload)",
             "crate::argument_record::validate_pointer_payload(kind, &[])"),
        ])
        self.check_edits("ivm_abi/src/pointer_abi.rs", [
            ("ivm_argument_read", "ABI_V1_POINTER_TYPES.contains(&ty)", "true"),
        ])

    def test_ivm_argument_host(self):
        self.check_edits("iroha_core/src/executor_initial_permission_authority.rs", [
            ("ivm_argument_host", "call,\n                transaction.metadata(),\n                summary.prepared_contract(),",
             "call,\n                &Metadata::default(),\n                summary.prepared_contract(),"),
        ])
        self.check_edits("iroha_core/src/executor.rs", [
            ("ivm_argument_host", "canonical_arguments.as_deref() != invocation.arguments.as_deref()", "false"),
            ("ivm_argument_host", "Arc::<[u8]>::from(arguments),", "Arc::<[u8]>::from([]),"),
            ("ivm_argument_host", "record.precharge_vm(&mut runtime)", "Ok(())"),
        ])
        self.check_edits("iroha_core/src/pipeline/overlay.rs", [
            ("ivm_argument_host", ".is_bound_to(schema, arguments)", ".is_bound_to(schema, &[])"),
        ])
        self.check_edits("iroha_core/src/smartcontracts/ivm/host.rs", [
            ("ivm_argument_host", "host.entrypoint_argument_record = record;", "host.entrypoint_argument_record = None;"),
            ("ivm_argument_host", "self.entrypoint_argument_record.clone()", "None"),
        ])

    def test_ivm_root_word_tables(self):
        self.check_edits("ivm/src/argument_record.rs", [
            ("ivm_tables", "for root in &plan.roots {", "for root in plan.roots.iter().rev() {"),
            ("ivm_tables", "vm.store_u64(pointer + (index * 8) as u64, *word)?;",
             "vm.store_u64(pointer + index as u64, *word)?;"),
            ("ivm_tables", "vm.write_register(10, table_pointer)?;", "vm.write_register(10, 0)?;"),
            ("ivm_tables", "vm.set_register(11, 0);", "vm.set_register(11, 1);"),
            ("ivm_tables", "let result_base = vm.alloc_heap(result_bytes)?;", "let result_base = vm.register(10);"),
            ("ivm_tables", "vm.set_register(13, result_words as u64);", "vm.set_register(13, 0);"),
        ])
        self.check_edits("ivm/src/host/syscall_context.rs", [
            ("ivm_tables", "IVM::store_u64(self, addr, value)", "IVM::store_u64(self, addr + 8, value)"),
        ])
        self.check_edits("ivm/src/memory.rs", [
            ("ivm_tables", "let addr = Memory::HEAP_START + self.heap_alloc;", "let addr = Memory::HEAP_START;"),
        ])

    def test_ivm_alu_and_literals(self):
        self.check_edits("ivm/src/ivm.rs", [
            ("ivm_alu", "u64::from(lhs == rhs)", "u64::from(lhs != rhs)"),
            ("ivm_alu", "u64::from(lhs != rhs)", "u64::from(lhs == rhs)"),
            ("ivm_alu", ".wrapping_mul(self.registers.get_observed(register_observer, rs2))",
             ".saturating_mul(self.registers.get_observed(register_observer, rs2))"),
            ("ivm_alu", "self.registers.get_observed(register_observer, rs1) ^ imm",
             "self.registers.get_observed(register_observer, rs1) | imm"),
            ("ivm_literals", "instruction::wide::memory::LDLIT => Some(false)",
             "instruction::wide::memory::LDLIT => Some(true)"),
            ("ivm_literals", "self.registers.set_observed(register_observer, rd, pointer);",
             "self.registers.set_observed(register_observer, rd, index as u64);"),
            ("ivm_literals", "let DecodedLiteral::I64(value) = self", "let DecodedLiteral::Pointer(value) = self"),
        ])
        self.check_edits("ivm/src/ivm/literal_table.rs", [
            ("ivm_literals", "directory.iter().map(|value|", "directory.iter().skip(1).map(|value|"),
        ])
        self.check_edits("ivm_abi/src/metadata/literal_table.rs", [
            ("ivm_literals", "u64::try_from(target - self.header_len)", "u64::try_from(target)"),
            ("ivm_literals", "ValidatedLiteral::I64(u64::from_le_bytes(", "ValidatedLiteral::I64(u64::from_be_bytes("),
        ])

    def test_ivm_callable_tapes(self):
        self.check_edits("ivm_abi/src/call/schema/codec.rs", [
            ("ivm_cs1", 'b"CS1\\0"', 'b"CS2\\0"'),
            ("ivm_cs1", "norito::core::read_seq_len_slice(&bytes[MAGIC.len()..])?",
             "norito::core::read_len_from_slice(&bytes[MAGIC.len()..])?"),
            ("ivm_cs1", "2 => Kind::Quantity,", "2 => Kind::Decimal,"),
            ("ivm_cs1", "fields: field::<Vec<String>>(bytes, &mut offset)?,", "fields: vec![],"),
            ("ivm_cs1", "1 => Node::Tuple(field(bytes, &mut offset)?),", "1 => Node::Tuple(2),"),
            ("ivm_cs1", "6 => Node::Unit,", "6 => Node::StateRoot,"),
            ("ivm_cs1", "if schema.analyze().is_none()", "if false"),
            ("ivm_cs1", "if used != bytes.len()", "if used > bytes.len()"),
        ])

    def test_ivm_callable_widths(self):
        self.check_edits("ivm_abi/src/call/schema/analysis.rs", [
            ("ivm_widths", "CallTypeNodeV1::Tuple(arity) => *arity >= 2", "CallTypeNodeV1::Tuple(_) => true"),
            ("ivm_widths", "&& unique_fields(fields)", "&& true"),
            ("ivm_widths", "let mut words = 1;", "let mut words = 0;"),
            ("ivm_widths", "summary.words.checked_add(words)?", "summary.words.checked_add(1)?"),
            ("ivm_widths", "CallTypeNodeV1::Tuple(_) => parent.words", "CallTypeNodeV1::Tuple(_) => 1"),
            ("ivm_widths", "1\n                    }\n                    CallTypeNodeV1::Struct",
             "parent.words\n                    }\n                    CallTypeNodeV1::Struct"),
        ])
        self.check_edits("iroha_data_model/src/smart_contract/entrypoint/type_structure.rs", [
            ("ivm_widths", "Self::Struct { fields, .. } => fields.len()", "Self::Struct { .. } => 0"),
        ])
        self.check_edits("ivm_abi/src/call.rs", [
            ("ivm_widths", "results.root_count() == 1", "results.root_count() >= 1"),
        ])

    def test_ivm_callable_identity(self):
        self.check_edits("ivm_artifact_admission/src/policy.rs", [
            ("ivm_callables", "previous.is_some_and(|pc| callable.entry_pc <= pc)",
             "previous.is_some_and(|pc| callable.entry_pc < pc)"),
            ("ivm_callables", "declared_roots != expected_roots", "declared_roots.len() != expected_roots.len()"),
            ("ivm_callables", "offset_words.checked_mul(4)?", "offset_words.checked_mul(8)?"),
        ])
        self.check_edits("ivm_abi/src/call/schema/conversion.rs", [
            ("ivm_callables", "offset == self.nodes.len()", "offset <= self.nodes.len()"),
            ("ivm_callables", "name == &product.name && fields == &product.fields", "fields == &product.fields"),
        ])
        self.check_edits("ivm/src/call_runtime.rs", [
            ("ivm_callables", "CallTypeNodeV1::Unit if word == 0", "CallTypeNodeV1::Unit"),
            ("ivm_callables", "EntrypointValueKindV1::Bool) if word <= 1", "EntrypointValueKindV1::Bool)"),
        ])
        self.check_edits("ivm/src/call_runtime/values.rs", [
            ("ivm_callables", "current.next = layout.subtree_end;", "current.next = index + 1;"),
            ("ivm_callables", "length > encoded_capacity", "length >= encoded_capacity"),
        ])

    def test_asset_register_windows(self):
        self.check_edits("ivm/spec/syscalls.toml", [
            ("ivm_nested_public", "r13=mintability:u64, r14=&DomainId(owning domain)", "r13=mintability:u64"),
            ("ivm_nested_public", 'number = "0x22"\nargs = "r10=&AccountId, r11=&AssetDefinitionId, r12=&Quantity"',
             'number = "0x22"\nargs = "r10=&AccountId, r11=&AssetDefinitionId"'),
            ("ivm_nested_public", 'number = "0x23"\nargs = "r10=&AccountId, r11=&AssetDefinitionId, r12=&Quantity"',
             'number = "0x23"\nargs = "r10=&AccountId, r11=&AssetDefinitionId"'),
            ("ivm_nested_public", "r13=&Quantity, r14=&DataSpaceId or 0", "r13=&Quantity"),
        ])
        self.check_edits("ivm/src/ivm.rs", [
            ("ivm_nested_public", "SYSCALL_ARGS_3: &[usize] = &[10, 11, 12]",
             "SYSCALL_ARGS_3: &[usize] = &[10, 11, 13]"),
            ("ivm_nested_public", "SYSCALL_ARGS_5: &[usize] = &[10, 11, 12, 13, 14]",
             "SYSCALL_ARGS_5: &[usize] = &[10, 11, 14]"),
        ])

    def test_asset_quote(self):
        self.check_edits("ivm/src/gas.rs", [
            ("ivm_asset_quote", "wide::system::SCALL => Some(5)", "wide::system::SCALL => Some(0)"),
            ("ivm_asset_quote", "CONSERVATIVE_SYSCALL_GAS_BASE: u64 = 4_096",
             "CONSERVATIVE_SYSCALL_GAS_BASE: u64 = 0"),
            ("ivm_asset_quote", "CONSERVATIVE_SYSCALL_RESPONSE_MULTIPLIER: u64 = 4",
             "CONSERVATIVE_SYSCALL_RESPONSE_MULTIPLIER: u64 = 1"),
        ])
        self.check_edits("ivm/src/host/syscall_quote.rs", [
            ("ivm_asset_quote", "self.check_public_inputs(number)?;", "();"),
        ])
        self.check_edits("ivm/src/host.rs", [
            ("ivm_asset_quote", "| syscalls::SYSCALL_REGISTER_ASSET\n", "\n"),
            ("ivm_asset_quote", "for &register in crate::ivm::syscall_public_input_registers(number)",
             "for &register in &[10, 11, 14]"),
            ("ivm_asset_quote", "if pointer == 0 {", "if pointer < 32 {"),
            ("ivm_asset_quote", ".map_or(0, |(_, payload_len)|", ".map_or(39, |(_, payload_len)|"),
            ("ivm_asset_quote", "argument_bytes.saturating_add(payload_len)", "argument_bytes.max(payload_len)"),
            ("ivm_asset_quote", "Memory::INPUT_SIZE.saturating_add(Memory::OUTPUT_SIZE)", "Memory::OUTPUT_SIZE"),
        ])

    def test_asset_prepare(self):
        self.check_edits("iroha_core/src/smartcontracts/ivm/host/generic_carrier.rs", [
            ("asset_prepare", "if vm.syscall_policy() != ivm::SyscallPolicy::AbiV1GenericCarrier", "if false"),
            ("asset_prepare", "if vm.quote().syscall_policy() != ivm::SyscallPolicy::AbiV1GenericCarrier", "if false"),
        ])
        self.check_edits("iroha_core/src/smartcontracts/ivm/host.rs", [
            ("asset_prepare", "if Self::is_default_forwarded_syscall(number)", "if true"),
            ("asset_prepare", "let response_quote = match number {",
             "let response_quote = match number {\n            ivm::syscalls::SYSCALL_MINT_ASSET => Some(150),"),
            ("asset_prepare", "_ => None,\n        };\n        if let Some(quote) = response_quote",
             "_ => Some(0),\n        };\n        if let Some(quote) = response_quote"),
            ("asset_prepare", "vm.conservative_syscall_gas_quote(number)", "Ok(0)"),
            ("asset_dispatch", "Some(crate::gas::BASE_TRANSFER)", "Some(0)"),
        ])

    def test_asset_pricing(self):
        self.check_edits("iroha_core/src/gas.rs", [
            *(("asset_pricing", f"const BASE_{name}: u64 = {amount};", f"const BASE_{name}: u64 = 0;")
              for name, amount in (("REGISTER", 200), ("MINT", 150), ("BURN", 150), ("TRANSFER", 180))),
            ("asset_pricing", "Ok(meter_instruction_without_proof_attachment(instr, zk_gas))", "Ok(0)"),
            ("asset_pricing", "RegisterBox::Role(_) => BASE_REGISTER,", "RegisterBox::Role(_) => BASE_REGISTER + 1,"),
            ("asset_pricing", "MintBox::Asset(_) => BASE_MINT", "MintBox::Asset(_) => 1"),
            ("asset_pricing", "BurnBox::Asset(_) => BASE_BURN", "BurnBox::Asset(_) => 1"),
            ("asset_pricing", "TransferBox::Nft(_) => {\n                BASE_TRANSFER",
             "TransferBox::Nft(_) => {\n                BASE_TRANSFER + 1"),
            (None, "return 250_000_u64", "return 350_000_u64"),
        ])

    def test_asset_reserve_and_refusal(self):
        self.check_edits("ivm/src/ivm.rs", [
            ("ivm_dispatch", "self.gas_remaining -= cost;", "self.gas_remaining -= 1;"),
            ("ivm_nested_quote", "if unlikely(self.gas_remaining < gas)", "if unlikely(self.gas_remaining <= gas)"),
            ("ivm_nested_escrow", "self.debit_gas(quoted)", "self.debit_gas(0)"),
            ("ivm_nested_escrow", "metered_gas.unwrap_or(quoted)", "metered_gas.unwrap_or(0)"),
        ])
        self.check_edits("ivm_abi/src/error.rs", [
            ("asset_pricing", "Self::Trap(VmTrap::Metered { gas, .. }) => Some(*gas)",
             "Self::Trap(VmTrap::Metered { gas, .. }) => None"),
            ("asset_pricing", "let gas = self.metered_gas();", "let gas = Some(0);"),
        ])
        self.check_edits("iroha_core/src/smartcontracts/ivm/host.rs", [
            ("asset_pricing", "resource: ivm::HostOutputResource::Items,", "resource: ivm::HostOutputResource::Bytes,"),
            ("asset_queue", "let gas = crate::gas::meter_instruction(&instr, &self.confidential_gas)",
             "let gas = Ok(0)"),
        ])

    def test_asset_public_reads(self):
        self.check_edits("iroha_core/src/smartcontracts/ivm/host.rs", [
            ("asset_dispatch", "&Self::decode_tlv_blob(vm, vm.public_register(11)?)?",
             "&Self::decode_tlv_blob(vm, vm.public_register(10)?)?"),
            ("asset_dispatch", "vm.public_register(14)?, PointerType::DomainId",
             "vm.public_register(13)?, PointerType::DomainId"),
            ("asset_dispatch", "let amount_ptr = vm.public_register(12)?;", "let amount_ptr = vm.public_register(11)?;"),
            ("asset_dispatch", "SYSCALL_BURN_ASSET => {\n                    let account_ptr = vm.public_register(10)?;",
             "SYSCALL_BURN_ASSET => {\n                    let account_ptr = vm.public_register(11)?;"),
            ("asset_dispatch", "let dataspace_ptr = vm.public_register(14)?;",
             "let dataspace_ptr = vm.public_register(13)?;"),
            ("asset_pointers", "let tlv = vm.public_tlv(ptr)?;", "let tlv = vm.public_tlv(0)?;"),
            ("asset_pointers", "let tlv = Self::decode_pointer_tlv(vm, ptr, expected)?;",
             "let tlv = vm.public_tlv(ptr)?;"),
            ("asset_pointers", "Self::decode_pointer_tlv(vm, ptr, PointerType::Quantity)?",
             "Self::decode_pointer_tlv(vm, ptr, PointerType::Int)?"),
        ])
        self.check_edits("ivm_abi/src/pointer_abi.rs", [
            ("ivm_nested_policy", "0x0001 => Some(Self::AccountId)", "0x0001 => Some(Self::AssetDefinitionId)"),
            ("ivm_nested_policy", "0x0002 => Some(Self::AssetDefinitionId)", "0x0002 => Some(Self::AssetId)"),
            ("ivm_nested_policy", "0x0006 => Some(Self::Blob)", "0x0006 => Some(Self::NoritoBytes)"),
            ("ivm_nested_policy", "0x0008 => Some(Self::DomainId)", "0x0008 => Some(Self::Name)"),
        ])

    def test_asset_identifier_frames(self):
        self.check_edits("norito/src/lib.rs", [
            ("asset_pointers", "decode_canonical_with_limits(bytes, limits))",
             "decode_canonical_with_limits(&bytes[1..], limits))"),
            ("asset_pointers", "verify_exact_frame_with_layout_code(slot.value()?, bytes, layout_code)", "Ok(())"),
        ])
        self.check_edits("norito/src/core.rs", [
            ("asset_pointers", "self.check_schema::<T>()?;", "();"),
            ("asset_pointers", "!allowed.contains(&padding)", "false"),
            ("asset_pointers", "if crc64(payload) != self.checksum", "if false"),
            ("asset_pointers", "decode_field_erased(bytes, FieldDecodeBoundary::Canonical, slot)?;\n"
             "    if used != bytes.len()", "decode_field_erased(bytes, FieldDecodeBoundary::Canonical, slot)?;\n"
             "    if used > bytes.len()"),
        ])

    def test_dispatch_and_scope(self):
        self.check_edits("iroha_core/src/smartcontracts/ivm/host.rs", [
            ("asset_dispatch", "with_mintable(registration.mintable)", "with_mintable(Mintable::Infinitely)"),
            ("asset_dispatch", "let isi = Mint::asset_quantity", "let isi = Burn::asset_quantity"),
            ("asset_dispatch", "let isi = Burn::asset_quantity", "let isi = Mint::asset_quantity"),
            ("asset_dispatch", "AssetId::with_scope(asset_def, from, scope)", "AssetId::of(asset_def, to)"),
            ("asset_dispatch", "if register == 14 &&", "if register == 13 &&"),
            ("asset_pointers", "if tlv.type_id != expected {", "if tlv.type_id == expected {"),
            ("asset_pointers", "QuantityValueV1::decode_frame(tlv.payload)", "QuantityValueV1::decode_frame(&[])"),
            ("asset_scope", "AssetBalancePolicy::DataspaceRestricted, None) =>",
             "AssetBalancePolicy::Global, None) =>"),
            ("asset_scope", ".take(self.asset_definition_queue_end)\n            .rev()", ".take(0)"),
            ("asset_scope", "state.asset_balance_policy(asset_def)", "Ok(AssetBalancePolicy::Global)"),
            # An unrelated domain-registration arm is outside the asset review.
            (None, "let isi = Register::domain(Domain::new(id));",
             "let isi = Register::domain(Domain::new(id)); // note"),
        ])

    def test_queue_and_admission(self):
        self.check_edits("iroha_core/src/smartcontracts/ivm/host.rs", [
            ("asset_queue", "|context| context.contract_subject.clone()", "|_| self.authority.clone()"),
            ("asset_queue", "self.enqueue_priced_instruction(instr);", "drop(instr);"),
            ("asset_queue", "queued_len: self.queued.len(),", "queued_len: 0,"),
            ("asset_queue", "self.queued.truncate(queued_len)", "self.queued.truncate(0)"),
            ("asset_queue", "self.asset_definition_queue_end.min(queued_len)", "queued_len"),
            ("asset_queue", "self.asset_definition_queue_end = self.queued.len() + 1",
             "self.asset_definition_queue_end = self.queued.len()"),
            ("asset_queue", "self.queued.len() + staged_end", "staged_end"),
            ("asset_queue", "self.queued.extend(staged)", "self.queued = staged"),
            ("asset_queue", "if staged_end != 0 {", "if staged_end == 0 {"),
            ("asset_admission", "self.written.checked_add(bytes.len())", "self.written.checked_add(0)"),
            ("asset_admission", "self.instruction_queue_count.saturating_add(items)", "items"),
            ("asset_admission", "attempted_items > limits.max_items", "attempted_items >= limits.max_items"),
            ("asset_admission", "attempted_bytes > limits.max_bytes", "attempted_bytes >= limits.max_bytes"),
            ("asset_admission", "RETAINED_ITEM_OVERHEAD_BYTES: u64 = 64", "RETAINED_ITEM_OVERHEAD_BYTES: u64 = 0"),
            ("asset_admission", "self.instruction_queue_count = output_count_before",
             "self.instruction_queue_count = 0"),
        ])

    def test_publication_and_model(self):
        self.check_edits("ivm/src/host/stateless_memory.rs", [
            ("asset_pointers", "vm.write_register(10, 0)?", "vm.write_register(10, source + 1)?"),
        ])
        self.check_edits("iroha_primitives/src/numeric_abi.rs", [
            ("asset_quantity", "if frame[6..22] != schema", "if frame[6..22] == schema"),
            ("asset_quantity", "if used != body.len()", "if used > body.len()"),
        ])
        self.check_edits("iroha_primitives/src/numeric.rs", [
            ("asset_quantity", "if value.mantissa.is_negative() {", "if false {"),
            ("asset_model", "MAX_DECIMAL_SCALE: u32 = 28", "MAX_DECIMAL_SCALE: u32 = 27"),
        ])
        self.check_edits("iroha_data_model/src/asset/definition.rs", [
            ("asset_model", "trimmed.len() > MAX_ASSET_NAME_LEN", "trimmed.len() >= MAX_ASSET_NAME_LEN"),
            ("principal", "u32::try_from(word - 1)", "u32::try_from(word)"),
        ])
        self.check_edits("iroha_data_model/src/isi/transfer.rs", [
            ("asset_model", "source: asset_id,", "source: other,"),
        ])

    def test_effect_delivery(self):
        self.check_edits("iroha_core/src/smartcontracts/ivm/host.rs", [
            ("asset_retain", "if effect.contract_runtime_context.is_none()", "if true"),
            ("asset_retain", "if effect.entrypoint_authorization.is_none()", "if false"),
            ("asset_retain", "self.drain_queued_effects_with_fallback(contract_runtime_context);",
             "self.drain_queued_effects();"),
            ("asset_apply", "if has_contract_effect && root_authorization.is_none()", "if false"),
            ("asset_apply", "if !authorization.descends_from(root)", "if false"),
            ("asset_apply", "|| *authority != context.contract_subject", "|| false"),
            ("asset_apply", "context.entrypoint != authorization.entrypoint", "false"),
            ("asset_apply", "for queued in self.queued {", "for queued in self.queued.into_iter().rev() {"),
            ("asset_apply", "tx.admit_host_execution_effects(QueuedEffect::instructions(&self.queued))?;",
             "tx.admit_host_execution_effects(QueuedEffect::instructions(&[]))?;"),
            ("asset_apply", "executor.execute_borrowed_overlay_instruction(\n                        tx,\n"
             "                        &effect_authority,", "executor.execute_borrowed_overlay_instruction(tx, authority,"),
            ("asset_apply", "contract_runtime_context.as_ref(),\n                    )?;\n"
             "                    executed.push(instruction);", "None,\n                    )?;"),
            ("asset_apply", "executed.push(instruction);", "executed.push(instruction); continue;"),
        ])
        self.check_edits("iroha_core/src/smartcontracts/ivm/host/contract_calls.rs", [
            ("asset_context", "self.authority = caller.contract_subject.clone();", "self.authority = subject.clone();"),
            ("asset_context", ".with_parent(self.current_entrypoint_authorization.clone())", ".with_parent(None)"),
            ("asset_context", "if is_view || returned_error", "if is_view"),
            ("asset_context", "if custody.is_err()", "if false"),
        ])

    def test_live_grants(self):
        self.check_edits("iroha_core/src/executor.rs", [
            ("asset_context", "host.set_contract_entrypoint_authorization(Some(entrypoint_authorization))",
             "host.set_contract_entrypoint_authorization(None)"),
            ("asset_grants", "parent.descends_from(root)", "true"),
            ("asset_grants", "if self.authority != parent_subject.subject", "if false"),
            ("asset_grants", "if authority != &self.authority", "if false"),
            ("asset_grants", "parent.validate_live(world)?;", ""),
            ("asset_grants", "if live_code_hash != self.code_hash", "if false"),
            ("asset_grants", "binding.lifecycle.revision != self.lifecycle_revision", "false"),
            ("asset_retain", "host.finish_contract_result(&runtime)", "Ok(false)"),
            ("asset_retain", "if validation_outcome == crate::validation_fee::OpaqueDeferredValidationOutcome::NoOp",
             "if false"),
            ("asset_retain", "let executed = artifacts.apply_to_transaction_with_lifecycle(",
             "let executed = other.apply_to_transaction_with_lifecycle("),
        ])
        self.check_edits("iroha_core/src/executor_initial_permission_authority.rs", [
            ("asset_grants", "if declaration != authorization", "if false"),
            ("asset_grants", "grant.contract == *contract_address && &grant.permission == name",
             "&grant.permission == name"),
            ("asset_grants", 'Ok(permission.payload().get() == "null")', "Ok(true)"),
        ])
        self.check_edits("iroha_core/src/smartcontracts/code.rs", [
            ("asset_grants", "if binding.lifecycle.active_code_hash.as_ref() != Some(code_hash)", "if false"),
        ])

    def test_borrowed_grant_search(self):
        self.check_edits("iroha_core/src/executor.rs", [
            ("asset_tokens", "Ok(grant) => Ok(Some(grant)),", "Ok(_) => Ok(None),"),
            ("asset_tokens", "Err(error) => match json_decode_attempt_error(error, |_| ())",
             "Err(error) => match other(error, |_| ())"),
            ("asset_tokens", 'if !cfg!(all(test, sumeragi_core_mutation = "HC30")) =>', "if false =>"),
            ("asset_grants", "permission.name() == name && inspect(permission)?", "inspect(permission)?"),
            ("asset_grants", "for role_id in world.account_roles_iter(authority)",
             "for role_id in world.account_roles_iter(authority).rev()"),
            ("asset_grants", "for permission in role.permissions()", "for permission in role.permissions().take(0)"),
        ])
        self.check_edits("iroha_core/src/execution_attempt.rs", [
            ("asset_tokens", "error => return ExecutionAttemptError::Rejected(rejected(error)),",
             "error => return defer(error),"),
            ("asset_tokens", "norito::json::Error::AllocationFailed => error.into_core_error()",
             "norito::json::Error::AllocationFailed => return reject(error)"),
            ("asset_tokens", "_ if local_limit => Some(ExecutionDeferral::ActiveMemoryCapacity)",
             "_ if local_limit => None"),
        ])
        self.check_edits("iroha_core/src/state.rs", [
            ("asset_tokens", "self.account(account_id)?;\n        Ok(self.account_inherent_permissions(account_id))",
             "Ok(self.account_inherent_permissions(account_id))"),
            ("asset_tokens", ".range(RoleIdByAccountBounds::new(id))", ".iter()"),
        ])
        self.check_edits("iroha_core/src/state/range_bounds.rs", [
            ("asset_tokens", "role_id: MinMaxExt::Max,", "role_id: MinMaxExt::Min,"),
            (None, "name: MinMaxExt::Min,", "name: MinMaxExt::Min, // unrelated NFT range"),
        ])
        self.check_edits("iroha_data_model/src/role.rs", [
            ("asset_tokens", "self.permissions.iter()", "self.permissions.iter().rev()"),
        ])

    def test_live_subject_and_alias(self):
        self.check_edits("iroha_core/src/smartcontracts/code.rs", [
            ("asset_identity", "if self.subject != expected", "if false"),
            ("asset_identity", "if world.accounts().get(&binding.subject).is_none()", "if false"),
            ("asset_identity", "if binding.lifecycle.active_code_hash != indexed_active_code_hash", "if false"),
            ("asset_identity", "state.world().contract_aliases().get(alias) != Some(contract_address)", "false"),
        ])
        self.check_edits("iroha_core/src/executor.rs", [
            ("asset_grants", "if live_alias_binding != self.contract_alias_binding", "if false"),
            ("asset_grants", "if reverse_alias != self.contract_alias", "if false"),
            ("asset_grants", "world.contract_aliases().get(alias) != Some(&self.contract_address)", "false"),
            ("asset_grants", "address == &self.contract_address && Some(alias) != self.contract_alias.as_ref()",
             "false"),
        ])
        self.check_edits("iroha_data_model/src/smart_contract.rs", [
            ("asset_identity", "self.active_code_hash != self.retained_code_hash", "false"),
            ("asset_identity", "bytes.copy_from_slice(&payload[1..9]);", "bytes.copy_from_slice(&payload[2..10]);"),
            ("asset_manifest", 'declaration.name.as_ref() != "anyone"', "true"),
            ("asset_manifest", "pair[0].name < pair[1].name", "pair[0].name <= pair[1].name"),
        ])
        self.check_edits("iroha_core/src/executor/root_scope.rs", [
            ("asset_identity", "address.dataspace_id().ok() != Some(dataspace_id)", "false"),
            ("asset_identity", "artifact_dataspace()? != dataspace_id", "false"),
        ])

    def test_address_and_subject_framing(self):
        self.check_edits("iroha_data_model/src/smart_contract.rs", [
            ("asset_address", "preimage.extend_from_slice(network_id.as_bytes());", ""),
            ("asset_address", "bech32::encode(Variant::Bech32m, hrp, &payload)",
             "bech32::encode(Variant::Bech32, hrp, &payload)"),
            ("asset_address", "if value.trim() != value", "if false"),
            ("asset_address", "if hrp.as_str() != CONTRACT_ADDRESS_HRP", "if false"),
            ("asset_address", "const CONTRACT_ADDRESS_VERSION_V1: u8 = 1;",
             "const CONTRACT_ADDRESS_VERSION_V1: u8 = 2;"),
            ("asset_address", "if payload.len() != CONTRACT_ADDRESS_PAYLOAD_LEN_V1",
             "if payload.len() < CONTRACT_ADDRESS_PAYLOAD_LEN_V1"),
            ("asset_address", "reserve_contract_json_decode(value.len(), 3)?;", ""),
            ("asset_identity", "&[self.as_str().as_bytes()]", "&[]"),
        ])
        self.check_edits("iroha_data_model/src/bech32.rs", [
            ("asset_address", "if has_upper && has_lower", "if false"),
            ("asset_address", "&& polymod.0 != Variant::Bech32.target_residue()", ""),
        ])
        self.check_edits("iroha_data_model/src/account/protocol_domains.rs", [
            ("asset_address", 'b"iroha:contract-subject:v1"', 'b"iroha:contract-subject:v2"'),
        ])
        self.check_edits("iroha_data_model/src/account/commitment.rs", [
            ("asset_address", "write_frame(sink, domain.as_bytes());", "sink.put(domain.as_bytes());"),
        ])

    def test_admitted_borrow_and_quote(self):
        self.check_edits("iroha_core/src/tx.rs", [
            ("asset_transaction", "signature_prechecked,\n        )?;\n        Ok(Self(tx))", "Ok(Self(other))"),
            ("asset_transaction", "AdmittedEntrypoint(self.entrypoint())", "AdmittedEntrypoint(other)"),
            ("asset_transaction", ".schedule_keyed_state(signed.transaction(), state_transaction)",
             ".schedule_keyed_state(other, state_transaction)"),
        ])
        self.check_edits("iroha_core/src/sumeragi/lanes/routing.rs", [
            ("asset_root_scope", "scope @ RootScopeReadScope::IngressQuote { first: true }",
             "scope @ RootScopeReadScope::IngressQuote { first: false }"),
            ("asset_root_scope", "*completed = latest.take();", "*completed = None;"),
        ])
        self.check_edits("iroha_torii/src/app_auth.rs", [
            ("asset_network", "if !canonical_request_auth_headers_present(headers)? {",
             "if canonical_request_auth_headers_present(headers)? {"),
        ])

    def test_signed_deployment_network(self):
        self.check_edits("iroha_torii/src/app_auth.rs", [
            ("asset_network", "if network_id != state.network_id_ref()", "if false"),
            ("asset_network", "let message = bounded_canonical_network_request_message(\n        network_id,",
             "let message = bounded_canonical_network_request_message(\n        other_network,"),
            ("asset_network", "canonical_request_replay_binding(network_id, headers, request)?",
             "canonical_request_replay_binding(other_network, headers, request)?"),
        ])
        self.check_edits("iroha_core/src/tx.rs", [
            ("asset_network", "if tx.domain() != &expected_domain", "if false"),
        ])
        self.check_edits("iroha_core/src/smartcontracts/isi/world.rs", [
            ("asset_network", "ContractAddress::derive(\n                state_transaction.network_id(),",
             "ContractAddress::derive(\n                other_network,"),
            ("asset_network", "if contract_address != derived_address", "if false"),
            ("asset_network", "&state_transaction.nexus.dataspace_catalog,\n            ) {",
             "&other.dataspace_catalog,\n            ) {"),
        ])
        self.check_edits("iroha_core/src/smartcontracts/code.rs", [
            ("asset_network", 'namespace == "*" || namespace == contract_address.as_str()', 'namespace == "*"'),
            ("asset_network", "*namespace == dataspace_token", "false"),
            ("asset_network", ".is_some_and(|entry| entry.id == dataspace_id)", ".is_some()"),
        ])

    def test_pending_marker_publication(self):
        self.check_edits("iroha_core/src/executor.rs", [
            ("asset_completion", "host.set_contract_lifecycle_transition(&call.contract_address, pending);", ""),
        ])
        self.check_edits("iroha_core/src/smartcontracts/ivm/host.rs", [
            ("asset_completion", "self.insert_access_durable_read_path(marker.as_ref());", ""),
            ("asset_completion", "self.stage_durable_state_update(marker, None);", ""),
            ("asset_completion", "self.durable_state_overlay.insert(key.clone(), value);", ""),
            ("asset_queue", "self.asset_definition_queue_end = 0;\n        self.durable_state_overlay.clear();",
             "self.asset_definition_queue_end = 0;"),
            ("asset_apply", "crate::smartcontracts::code::validate_contract_lifecycle_state_completion(",
             "weaker_check("),
            ("asset_apply", "kaizen hook is still running.\n        if let Some((contract_address, pending)) = lifecycle_completion",
             "kaizen hook is still running.\n        if let Some((contract_address, pending)) = None"),
        ])

    def test_holds_and_lifecycle_markers(self):
        self.check_edits("iroha_data_model/src/smart_contract.rs", [
            ("asset_identity", "if self.revision == 0", "if false"),
            ("asset_identity", "if self.pending_owner.as_ref() == Some(&self.owner)", "if false"),
            ("asset_identity", "hold.reason.trim().is_empty()", "false"),
            ("asset_identity", "hold.expires_at_height <= hold.imposed_at_height",
             "hold.expires_at_height < hold.imposed_at_height"),
            ("asset_identity", "height < hold.expires_at_height", "height <= hold.expires_at_height"),
        ])
        self.check_edits("iroha_core/src/state.rs", [
            ("asset_identity", "pub alias: ContractAlias,", "pub alias: Option<ContractAlias>,"),
            ("asset_lifecycle", "let ordinal = self.lifecycle_transition_ordinal;", "let ordinal = 0;"),
        ])
        self.check_edits("iroha_core/src/smartcontracts/code.rs", [
            ("asset_lifecycle", "if canonical.as_slice() != encoded", "if false"),
            ("asset_lifecycle", "if record.domain != CONTRACT_LIFECYCLE_RECORD_MAGIC", "if false"),
            ("asset_selectors", "if binding.lifecycle.is_held_at(height)", "if false"),
            ("asset_selectors", "if pending.code_hash() == executing_code_hash =>", "=>"),
            ("asset_selectors", "(EntryPointKind::Kotoage | EntryPointKind::View, Some(pending)) => {",
             "(EntryPointKind::Kotoage | EntryPointKind::View, Some(pending)) => { return Ok(None);"),
            ("asset_lifecycle", "if current != Some(expected)", "if current.is_none()"),
            ("asset_lifecycle", "validate_contract_lifecycle_completion(world, contract_address, expected)?;", ""),
        ])
        self.check_edits("iroha_core/src/executor.rs", [
            ("asset_lifecycle", "parent.validate_execution_allowed(world, execution_height)?;", ""),
        ])
        self.check_edits("iroha_core/src/pipeline/overlay.rs", [
            ("asset_lifecycle", "authorization.validate_at_height(world, execution_height)",
             "authorization.validate(world)"),
        ])

    def test_root_dataspace_and_manifest_profile(self):
        self.check_edits("iroha_core/src/sumeragi/lanes/routing.rs", [
            ("asset_identity", "if metadata.validate().is_err()", "if false"),
            ("asset_root_scope", "read.payload.ptr_eq(payload) || read.payload.get() == payload.get()", "true"),
        ])
        self.check_edits("iroha_data_model/src/parameter/system.rs", [
            ("asset_identity", 'Name::from_str("consensus_handshake_meta")', 'Name::from_str("other_meta")'),
        ])
        self.check_edits("iroha_core/src/executor/root_scope.rs", [
            ("asset_identity", "state.current_dataspace_id != Some(dataspace_id)", "false"),
            ("asset_identity", "state.world.current_dataspace_id != Some(dataspace_id)", "false"),
            ("asset_root_scope", "state.world.current_dataspace_id == Some(*dataspace)", "true"),
        ])
        self.check_edits("iroha_core/src/executor_initial_permission_authority.rs", [
            ("asset_grants", "world.contract_instances().get(contract).ok_or_else",
             "world.contract_subject_bindings().get(contract).ok_or_else"),
            ("asset_manifest", "ContractArtifactId::new(dataspace, code_hash)",
             "ContractArtifactId::new(DataSpaceId::new(0), code_hash)"),
        ])
        self.check_edits("iroha_core/src/smartcontracts/ivm/profile.rs", [
            ("asset_profile", "abi_hash: id.abi_hash(),", "abi_hash: [0; 32],"),
            ("asset_profile", "metering: metering_id,", "metering: [0; 32],"),
            ("asset_profile", "self.id == IvmProfileId::C10_ABI_V1", "true"),
        ])
        self.check_edits("ivm_abi/src/profile.rs", [
            ("asset_profile", "C10_ABI_V1: Self = Self::of_policy(SyscallPolicy::AbiV1);",
             "C10_ABI_V1: Self = Self::of_policy(SyscallPolicy::AbiV1RuntimeLifecycle);"),
        ])
        self.check_edits("iroha_core/src/smartcontracts/code/registered_manifest.rs", [
            ("asset_manifest", "ResolvedIvmProfile::of_id(ivm::IvmProfileId::C10_ABI_V1).definition_id()",
             "ResolvedIvmProfile::of_id(ivm::IvmProfileId::C10_RUNTIME_LIFECYCLE).definition_id()"),
        ])

    def test_signed_catalog(self):
        self.check_edits("iroha_core/src/executor_initial_permission_authority.rs", [
            ("asset_manifest", ".and_then(|binding| binding.lifecycle.retained_code_hash)",
             ".and_then(|binding| binding.lifecycle.active_code_hash)"),
            ("asset_grants", "grant.contract == *contract_address && grant.entrypoint == entrypoint",
             "grant.contract == *contract_address"),
        ])
        self.check_edits("iroha_core/src/smartcontracts/code/registered_manifest.rs", [
            ("asset_manifest", "(None, Some(m), Some(id))", "(_, Some(m), Some(id))"),
            ("asset_manifest", "Self::C10(m) => &m.permissions,", "Self::C10(_) => &[],"),
            ("asset_manifest", "Self::C10(m) => m\n                .entrypoints\n                .as_ref()?\n"
             "                .iter()\n                .find(|e| e.name == name)", "Self::C10(m) => first(m)"),
            ("asset_registration", "!registered.agrees_with(verified.profile, verified.manifest)", "false"),
        ])
        self.check_edits("iroha_core/src/smartcontracts/isi/world.rs", [
            ("asset_registration", "let provenance = ensure_c10_manifest_signature(&manifest, state_transaction)?;",
             "let provenance = unchecked;"),
            ("asset_registration", "if !manifest.agrees_with(verified.profile, verified.manifest)", "if false"),
        ])
        self.check_edits("iroha_data_model/src/ivm_c10/manifest/signing.rs", [
            ("asset_registration", "permissions: BorrowedManifestValue(permissions),",
             "permissions: BorrowedManifestValue(&[]),"),
            ("asset_registration", "&& entrypoints == &other.entrypoints", "&& true"),
        ])
        self.check_edits("ivm_artifact_admission/src/lib.rs", [
            ("asset_declarations", "permissions: contract_interface.permissions.clone(),", "permissions: vec![],"),
        ])
        self.check_edits("ivm_artifact_admission/src/policy.rs", [
            ("asset_declarations", ".is_valid_for(entrypoint.kind, &contract_interface.permissions)",
             ".is_valid_for(EntryPointKind::View, &contract_interface.permissions)"),
        ])
        self.check_edits("ivm_abi/src/metadata.rs", [
            ("asset_declarations", "authorization: self.authorization.clone(),",
             "authorization: EntrypointAuthorizationV1::Anyone,"),
        ])

    def test_manifest_verifier_handoff(self):
        self.check_edits("iroha_core/src/smartcontracts/code/registered_manifest.rs", [
            ("asset_publisher", "use crate::smartcontracts::isi::helpers::verify_signature_for_signer;",
             "use other::verify_signature_for_signer;"),
            ("asset_registration", "&provenance.signature, &provenance.signer, &payload",
             "&provenance.signature, &provenance.signer, &[]"),
        ])
        self.check_edits("iroha_core/src/smartcontracts/isi/helpers.rs", [
            ("asset_publisher", "iroha_crypto::ed25519_parse_signature(signature.payload())?;",
             "let _ = iroha_crypto::ed25519_parse_signature(signature.payload());"),
            ("asset_publisher", "signature.verify(signer, payload)", "signature.verify(signer, &[])"),
            (None, "pub fn instruction_error_as_query_failure(", "pub fn unrelated_query_failure("),
        ])

    def test_publication_projection(self):
        self.check_edits("ivm_artifact_admission/src/lib.rs", [
            ("asset_projection",
             "verify_contract_artifact_owned(artifact, None, ivm_abi::IvmProfileId::C10_ABI_V1)",
             "verify_contract_artifact_with_declared_profile(artifact)"),
            ("asset_projection", "if contract_interface.abi_hash != expected_abi_hash", "if false"),
            ("asset_declarations", "states: Some(manifest_state_descriptors(&contract_interface.states)),",
             "states: None,"),
            # Offline publication does not traverse the generic compiler test harness.
            (None, "validate_koto_test_envelope(artifact, &parsed, &contract_interface)?;", ""),
        ])
        self.check_edits("ivm_abi/src/metadata/program_header.rs", [
            ("asset_projection", "super::parse_program_sections(self.bytes, self.metadata, self.profile)",
             "super::parse_program_sections(&[], self.metadata, self.profile)"),
        ])
        self.check_edits("iroha_data_model/src/ivm_c10/manifest.rs", [
            ("asset_projection", "pub triggers: Vec<TriggerDescriptorC10V1>,", "pub entry_pc: u64,"),
        ])
        self.check_edits("iroha_data_model/src/ivm_c10/manifest/signing.rs", [
            ("asset_projection", "dataspace_id: f.dataspace_id,", "dataspace_id: None,"),
        ])

    def test_publication_state_schema(self):
        self.check_edits("ivm_abi/src/metadata.rs", [
            ("asset_state_types", "EMBEDDED_STATE_TYPE_TAG_QUANTITY: u8 = 2",
             "EMBEDDED_STATE_TYPE_TAG_QUANTITY: u8 = 1"),
            ("asset_state_types", "MAX_EMBEDDED_STATE_TYPE_DEPTH_V1: usize = 256",
             "MAX_EMBEDDED_STATE_TYPE_DEPTH_V1: usize = 255"),
            ("asset_state_types", "if consumed == total", "if consumed <= total"),
            ("asset_state_types", "encode_embedded_state_owned_child(&value, &mut payload)?;",
             "encode_embedded_state_owned_child(&key, &mut payload)?;"),
            ("asset_state_types", "children.push(key);", "children.push(value);"),
            ("asset_state_types", "fields.reverse();", ""),
        ])
        self.check_edits("ivm_artifact_admission/src/policy.rs", [
            ("asset_state_names", "validate_state_descriptors(contract_interface)?;", ""),
            ("asset_state_names", "if !names.insert(state.name.clone())", "if false"),
            ("asset_state_names", "if !field_names.insert(field.name.as_str())", "if false"),
            ("asset_state_names", "if !is_supported_state_map_key(key)", "if false"),
        ])
        self.check_edits("ivm_artifact_admission/src/lib.rs", [
            ("asset_state_names", "name: state.name.clone(),", "name: String::new(),"),
            ("asset_state_names", 'EmbeddedStateType::Quantity => Some("quantity")',
             'EmbeddedStateType::Quantity => Some("decimal")'),
            ("asset_state_names", "in items.iter().enumerate().rev()", "in items.iter().enumerate()"),
            ("asset_state_names", 'pending.push(ManifestStateTypeFragment::Text(": "));',
             'pending.push(ManifestStateTypeFragment::Text(":"));'),
            ("asset_state_names", 'output.push_str("StateMap<");', 'output.push_str("Map<");'),
        ])
        self.check_edits("iroha_data_model/src/smart_contract.rs", [
            ("asset_state_names", "pub struct StateDescriptor {",
             "pub struct StateDescriptor {\n        pub slot: u64,"),
        ])

    def test_publication_signing_frame(self):
        self.check_edits("iroha_data_model/src/ivm_c10/manifest/signing.rs", [
            ("asset_signing_frame", "iroha_data_model::ivm_c10::ContractManifestSignaturePayloadC10V1",
             "iroha_data_model::smart_contract::ContractManifestSignaturePayload"),
            ("asset_signing_frame", "states: BorrowedManifestValue<'a, Option<Vec<StateDescriptor>>>,", ""),
            ("asset_registration",
             "norito::core::to_bytes_bounded(&self.signature_payload(), max_frame_bytes)",
             "norito::core::to_bytes_bounded(self, max_frame_bytes)"),
        ])
        self.check_edits("iroha_data_model/src/smart_contract/manifest_projection.rs", [
            ("asset_signing_frame", "self.0.serialize(writer)", "Ok(())"),
        ])
        self.check_edits("norito/src/core.rs", [
            ("asset_signing_frame", "if encoded_bytes > max_frame_bytes",
             "if encoded_bytes >= max_frame_bytes"),
            ("asset_signing_frame", "if end > self.max_len || end > self.out.capacity()",
             "if end > self.out.capacity()"),
            ("asset_signing_frame", "let checksum = crc64(&out[headroom..]);", "let checksum = crc64(out);"),
            ("asset_signing_frame", "crate::schema::identity::frame_hash::<T>()", "[0; 16]"),
        ])

    def test_selected_root_and_child(self):
        self.check_edits("ivm/src/prepared/entrypoints.rs", [
            ("asset_selectors", ".checked_add(descriptor.entry_pc)", ".checked_add(0)"),
            ("asset_selectors", "self.0.values().get(index)", "self.0.values().get(0)"),
        ])
        self.check_edits("iroha_core/src/executor.rs", [
            ("asset_selectors", "invocation.expected_code_hash != actual_code_hash", "false"),
            ("asset_selectors", "summary.prepared_contract().artifact() != code_bytes.as_slice()", "false"),
            ("asset_grants", "EntryPointKind::Kotoage => Ok(descriptor.authorization.clone())",
             "EntryPointKind::Kotoage | EntryPointKind::View => Ok(descriptor.authorization.clone())"),
            ("asset_grants", "EntryPointKind::Kotoage | EntryPointKind::View => Ok(descriptor.authorization.clone())",
             "_ => Ok(descriptor.authorization.clone())"),
        ])
        self.check_edits("iroha_core/src/smartcontracts/ivm/host/contract_calls.rs", [
            ("asset_context", "|| self.authority != authorization.authority", "|| false"),
            ("asset_nested", "identity.code_hash != binding.code_hash", "false"),
            ("asset_nested", "prepared.profile_id() != vm.profile_id()", "false"),
            ("asset_nested", ".get(binding.entrypoint as usize)", ".get(0)"),
            ("asset_nested", "prepared.entrypoint_requires_private_inputs(&entrypoint) != Some(false)", "false"),
            ("asset_nested", ".entrypoint_pc(&entrypoint)", '.entrypoint_pc("main")'),
        ])

    def test_nested_argument_handoff(self):
        self.check_edits("iroha_core/src/smartcontracts/ivm/host.rs", [
            ("asset_nested_input", "SYSCALL_CALL_CONTRACT => self.handle_call_contract(vm)",
             "SYSCALL_CALL_CONTRACT => Ok(0)"),
            ("asset_nested_input", "Self::quote_contract_call_descriptors(vm)?;", "();"),
            ("asset_nested_input", "u64::try_from(artifact_bytes)", "u64::try_from(0)"),
        ])
        self.check_edits("iroha_core/src/smartcontracts/ivm/host/contract_calls.rs", [
            ("asset_nested_input", "for register in 10..=15", "for register in 10..=13"),
            ("asset_nested_input", "(vm.public_register(12)? == 0) != (vm.public_register(13)? == 0)", "false"),
            ("asset_nested_input", "vm.public_register(15)? != result_words as u64", "false"),
            ("asset_nested_input", "vm.public_register(12)?,\n                argument_words,",
             "vm.public_register(14)?,\n                argument_words,"),
            ("asset_nested_input", "vm.public_register(12)?,\n                    argument_words,",
             "vm.public_register(14)?,\n                    argument_words,"),
            ("asset_nested_input", "vm.public_register(12)? != 0 || vm.public_register(13)? != 0", "false"),
            ("asset_nested_input", "call_budget.saturating_sub(boundary_gas)", "call_budget"),
            ("asset_nested_input", "value_record::install_captured_arguments(",
             "value_record::install_empty_captured_arguments("),
            ("asset_nested_input", "value_record::install_empty_captured_arguments(&mut child, result_words)",
             "Ok(())"),
            ("asset_nested_input", "if let Err(error) = installation", "if let Err(error) = Ok(())"),
            ("asset_context", "let run_result = vm.run_child(&mut child, self);", "let run_result = Ok(());"),
        ])

    def test_nested_public_tables(self):
        self.check_edits("ivm/src/host/syscall_context.rs", [
            ("ivm_nested_read", "IVM::ensure_owned_heap_range(self, address, len)", "Ok(())"),
            ("ivm_nested_read", "IVM::load_u64(self, addr)", "IVM::load_u64(self, addr + 8)"),
            ("ivm_nested_read", "self.ensure_public_memory(address, len)?;\n        self.memory.load_region",
             "self.memory.load_region"),
            ("ivm_nested_install", "child.run_with_host(host)", "Ok(())"),
        ])
        self.check_edits("ivm/src/host/syscall_quote.rs", [
            ("ivm_nested_read", "self.ensure_public_register(index)?;", "();"),
        ])
        self.check_edits("ivm/src/value_record/materialize.rs", [
            ("ivm_nested_read", "if !heap && !stack", "if false"),
            ("ivm_nested_read", "vm.ensure_public_memory(result_table, bytes)", "Ok(())"),
        ])

    def test_nested_privacy_mode(self):
        self.check_edits("ivm/src/ivm.rs", [
            ("ivm_entry", "self.zk_mode = image.metadata.mode & crate::metadata::mode::ZK != 0;",
             "self.zk_mode = false;"),
            ("ivm_nested_mode", "self.zk_trace_enabled = enabled;", "self.zk_mode = enabled;"),
            ("ivm_nested_mode", "self.registers.has_private() || !self.private_memory_bytes.is_empty()",
             "self.registers.has_private()"),
            ("ivm_nested_mode", "self.zk_mode = template.zk_mode;", "self.zk_mode = template.zk_trace_enabled;"),
            ("ivm_nested_mode", "self.registers.restore_from_template(&template.registers);", "();"),
        ])
        self.check_edits("ivm/src/registers.rs", [
            ("ivm_nested_mode", "self.tags.iter().any(|tag| *tag)", "false"),
            ("ivm_nested_mode", "self.tags[index] = false;", "self.tags[index] = true;"),
        ])
        self.check_edits("ivm/src/ivm/private_cleanup.rs", [
            ("ivm_nested_mode", ".scrub_private_ranges(&self.private_memory_bytes)?;", ".clear_tracking();"),
        ])
        self.check_edits("ivm/src/memory/private_scrub.rs", [
            ("ivm_nested_mode", "&mut self.data[start_index..end_index]", "&mut self.data[start_index..start_index]"),
        ])
        self.check_edits("ivm/src/private_memory_ranges.rs", [
            ("ivm_nested_mode", "for &range in &template.ranges[..]", "for &range in &template.ranges[..0]"),
        ])
        self.check_edits("iroha_core/src/smartcontracts/ivm/cache.rs", [
            ("ivm_nested_mode", "if vm.reset_from_runtime_template(&baseline).is_err()", "if false"),
        ])

    def test_nested_input_privacy(self):
        self.check_edits("ivm/src/parallel.rs", [
            ("ivm_nested_policy", "REGISTER_COUNT: usize = crate::instruction::wide::REGISTER_COUNT",
             "REGISTER_COUNT: usize = 15"),
        ])
        self.check_edits("ivm/src/host/syscall_quote.rs", [
            ("ivm_nested_policy", "index >= crate::parallel::REGISTER_COUNT", "false"),
            ("ivm_nested_read", "self.vm.ensure_public_register(index)", "Ok(())"),
        ])
        self.check_edits("ivm/src/ivm.rs", [
            ("ivm_registers", "if self.zk_mode && self.registers.tag(idx)", "if false"),
            ("ivm_nested_public", "if self.zk_mode {\n            for &register in syscall_public_input_registers",
             "if self.zk_trace_enabled {\n            for &register in syscall_public_input_registers"),
            ("ivm_nested_public", "let direct_len = 8;", "let direct_len = 7;"),
            ("ivm_nested_public", "self.memory.inspect_region(value, 7)", "self.memory.inspect_region(value, 8)"),
            ("ivm_nested_public", "self.ensure_public_memory(value, total).is_err()", "false"),
            ("ivm_nested_read", "self.ensure_public_memory(addr, 8)?;\n        let value = self.memory.load_u64",
             "let value = self.memory.load_u64"),
            ("ivm_results", "if !self.zk_mode || self.private_memory_bytes.is_empty()", "if !self.zk_mode"),
        ])
        self.check_edits("iroha_core/src/smartcontracts/ivm/host/contract_calls.rs", [
            ("asset_nested_input", "vm.quote_tlv_payload_len_at(vm.public_register(10)?, PointerType::Blob)",
             "vm.quote_tlv_payload_len_at(vm.public_register(11)?, PointerType::Blob)"),
            ("asset_nested_input", "vm.quote_tlv_payload_len_at(vm.public_register(11)?, PointerType::NoritoBytes)",
             "vm.quote_tlv_payload_len_at(vm.public_register(11)?, PointerType::Blob)"),
            ("asset_nested_input", "vm.validate_return_destination(\n            vm.public_register(14)?,",
             "vm.validate_return_destination(\n            vm.public_register(12)?,"),
        ])

    def test_nested_envelope_privacy(self):
        self.check_edits("ivm/src/host.rs", [
            ("ivm_nested_read", "vm.ensure_owned_public_tlv_range(address, 7)?;", "();"),
            ("ivm_nested_read", "vm.ensure_owned_tlv_range(address, total)?;", "();"),
            ("ivm_nested_read", "vm.inspect_public_bytes(address, total)?;", "vm.inspect_public_bytes(address, 7)?;"),
        ])
        self.check_edits("ivm/src/host/syscall_context.rs", [
            ("ivm_nested_read", "self.ensure_public_memory(address, len)?;\n        self.memory.inspect_region",
             "self.memory.inspect_region"),
            ("ivm_nested_read", "self.validate_tlv(address)", "self.validate_tlv(0)"),
        ])
        self.check_edits("ivm/src/ivm.rs", [
            ("ivm_argument_read", "end <= self.memory.code_len() && self.is_validated_literal_pointer(address)",
             "end <= self.memory.code_len()"),
            ("ivm_argument_read", "let envelope = self.memory.load_region(ptr, total)",
             "let envelope = self.memory.load_region(ptr, len)"),
        ])
        self.check_edits("ivm_abi/src/pointer_abi.rs", [
            ("ivm_nested_policy", "0x0009 => Some(Self::NoritoBytes)", "0x0009 => Some(Self::Blob)"),
            ("ivm_nested_policy", "0x0010 => Some(Self::Quantity)", "0x0010 => Some(Self::Int)"),
            ("ivm_nested_policy", "cell.set(self.previous)", "cell.set(None)"),
            ("header: pointer", "if expected_hash != computed", "if false"),
        ])
        self.check_edits("iroha_crypto/src/hash.rs", [
            ("ivm_nested_policy", "pub const LENGTH: usize = 32;", "pub const LENGTH: usize = 31;"),
        ])

    def test_nested_inspection_regions(self):
        self.check_edits("ivm/src/memory.rs", [
            ("ivm_nested_public", "self.checked_region_bounds(addr, len)?", "self.checked_region_bounds(addr, 7)?"),
            ("ivm_access", "let len_u32 = u32::try_from(len).map_err(|_| violation())?;",
             "let len_u32 = len as u32;"),
            ("ivm_access", "if end > self.data.len()", "if end > self.data.capacity()"),
            ("ivm_nested_regions", "Self::Funded(image) => image.as_slice()", "Self::Funded(_) => &[]"),
            ("ivm_nested_regions", "self.heap_limit = self.heap_limit.min(limit);", "self.heap_limit = limit;"),
        ])
        self.check_edits("ivm/src/call_frame.rs", [
            ("ivm_nested_regions", "Self::Funded(bits) => bits.as_slice()", "Self::Funded(_) => &[]"),
            ("ivm_nested_regions", "backing.as_ref().map_or(&[], ExecutionBuffer::as_slice)", "&[]"),
        ])
        self.check_edits("ivm/src/private_memory_ranges/storage.rs", [
            ("ivm_nested_regions", "ranges.as_ref().map_or(&[], ExecutionBuffer::as_slice)", "&[]"),
            ("ivm_nested_regions", "values[index] = value;", "values[0] = value;"),
            ("ivm_nested_regions", "ranges.truncate(len - range.len());", "ranges.truncate(0);"),
        ])

    def test_nested_argument_quote(self):
        self.check_edits("ivm/src/value_record/capture.rs", [
            ("ivm_nested_quote", "schema.word_count() != Some(words)", "false"),
            ("ivm_nested_quote", "vm.ensure_owned_heap_range(base, bytes)?;", "();"),
            ("ivm_nested_quote", "vm.ensure_public_memory(base, bytes)?;", "();"),
            ("ivm_nested_quote", "base + (offset * 8) as u64", "base"),
            ("ivm_nested_quote", "gas = gas.saturating_add(bytes as u64);", "gas = gas.saturating_add(1);"),
            ("ivm_nested_quote", "quote.pointer_bytes.saturating_add(quote.atoms)", "quote.pointer_bytes"),
        ])
        self.check_edits("ivm/src/gas.rs", [
            ("ivm_nested_quote", "G_CALL_CONTRACT: u64 = 16;", "G_CALL_CONTRACT: u64 = 8;"),
        ])

    def test_nested_argument_capture(self):
        self.check_edits("ivm/src/value_record/capture.rs", [
            ("ivm_nested_capture", "scratch.push_reserved(*byte);", "scratch.push_reserved(0);"),
            ("ivm_nested_capture", "for field in &schema.fields {\n        let mut node = 0;",
             "for field in schema.fields.iter().rev() {\n        let mut node = 0;"),
            ("ivm_nested_capture", "cursor.word_index != words || construction.atoms.len() != quote.atoms",
             "cursor.word_index != words"),
            (None, "fn live_capture_preserves_exact_pointer_bytes_and_schema_binding()",
             "fn unrelated_test_rename()"),
        ])
        self.check_edits("ivm/src/value_record.rs", [
            ("ivm_nested_capture", "context.load_u64(offset)", "context.load_u64(base)"),
            ("ivm_nested_capture", "Source::Result => cursor.public_scalar()", "Source::Result => Ok((0,0))"),
            ("ivm_nested_capture", "validate_pointer_payload(pointer_kind, tlv.payload, word_index)?;", "();"),
            ("ivm_nested_capture", "let envelope = budget.copy_pointer(envelope, word_index)?;",
             "let envelope = Vec::new();"),
        ])

    def test_nested_argument_installation(self):
        self.check_edits("ivm/src/value_record/materialize.rs", [
            ("ivm_nested_install", "if expected_pointer_type(*kind) != Some(tlv.type_id)", "if false"),
            ("ivm_nested_install", "if !record.belongs_to(budget)", "if false"),
            ("ivm_nested_install", "record.schema_hash\n        != funded_schema_hash(",
             "record.schema_hash\n        == funded_schema_hash("),
            ("ivm_nested_install", "if atom != record.atoms.len()", "if false"),
            ("ivm_nested_install", "vm.debit_gas(gas)?;", "();"),
            ("ivm_nested_install", "vm.alloc_host_tlv(envelope)?", "vm.alloc_host_tlv(&[])?"),
            ("ivm_nested_install", "vm.store_u64(destination, value)?;", "vm.store_u64(destination, 0)?;"),
            ("ivm_nested_install", "let mut destination = arguments;", "let mut destination = results;"),
            ("ivm_nested_install", "retain_captured_root_tables(0, 0, results, result_words)",
             "retain_captured_root_tables(0, 1, results, result_words)"),
        ])
        self.check_edits("ivm/src/call_runtime.rs", [
            ("ivm_nested_install", "entrypoint.argument_schema.as_ref() != schema", "false"),
            ("ivm_returns", "captured.pc != self.pc", "false"),
            ("ivm_returns", "self.set_register(10, captured.tables.argument_base);",
             "self.set_register(10, captured.tables.result_base);"),
        ])

    def test_nested_return_handoff(self):
        # The host's already-reviewed context bracket covers both the
        # successful child invocation and the caller's publication decision.
        self.check_edits("iroha_core/src/smartcontracts/ivm/host/contract_calls.rs", [
            ("asset_context", "run_result?;", "let _ = run_result;"),
            ("asset_context", "capture_completed_return_funded(&child, return_schema, &budget)",
             "capture_completed_return_funded(&child, other_schema, &budget)"),
            ("asset_context", "result_base,\n                result_words,",
             "result_base + 8,\n                result_words,"),
            ("asset_context", "child.remaining_gas().saturating_sub(quote.gas)", "child.remaining_gas()"),
            ("asset_context", ".checked_add(transfer_gas)", ".checked_add(0)"),
            ("asset_context", "Ok(total_gas)", "vm.set_register(10, result_base); Ok(total_gas)"),
        ])
        self.check_edits("ivm/src/sum.rs", [
            ("ivm_nested_return", "return Ok(false);", "return Ok(true);"),
            ("ivm_nested_return", "0 => Ok(true)", "0 => Ok(false)"),
        ])

    def test_nested_return_capture(self):
        self.check_edits("ivm/src/call_runtime/values.rs", [
            ("ivm_callables", "address: base,\n            repetitions: 1,\n            returned,",
             "address: base,\n            repetitions: 1,\n            returned: false,"),
            ("ivm_callables", "stack[depth] = child;", "stack[depth] = Sequence::default();"),
        ])
        self.check_edits("iroha_data_model/src/smart_contract/entrypoint.rs", [
            ("ivm_nested_return", "KOTODAMA_ENTRYPOINT_RETURN_SCHEMA_V1",
             "KOTODAMA_ENTRYPOINT_ARGUMENT_SCHEMA_V1"),
            ("ivm_nested_return", "Pointer(Vec<u8>),", "Pointer(Vec<u16>),"),
        ])
        self.check_edits("ivm/src/value_record.rs", [
            ("ivm_nested_return", "EntrypointValueTypeNodeV1::Tuple(arity) => usize::from(*arity)",
             "EntrypointValueTypeNodeV1::Tuple(_) => 1"),
            ("ivm_nested_capture", "EntrypointValueKindV1::AccountId => PointerType::AccountId",
             "EntrypointValueKindV1::AccountId => PointerType::Blob"),
        ])
        self.check_edits("ivm/src/value_record/capture.rs", [
            ("ivm_nested_return", "vm.memory.call_frames.completed_result_word(0)?", "vm.get_register(10)"),
            ("ivm_nested_return", "gas = gas.saturating_add(8);", "gas = gas.saturating_add(1);"),
            ("ivm_nested_return", "\n        vm.public_call_result_word(index)?;", "\n        ();"),
            ("ivm_nested_return", "capture_value_record_funded(vm, schema, base, words, budget)",
             "capture_value_record_funded(vm, schema, base + 8, words, budget)"),
            ("ivm_nested_return", "if node != schema.nodes.len()\n        || cursor.word_index != words",
             "if node != schema.nodes.len()"),
            ("ivm_nested_return", "schema_hash: hash,", "schema_hash: [0; 32],"),
        ])

    def test_nested_return_labels(self):
        self.check_edits("ivm_artifact_admission/src/policy.rs", [
            ("ivm_callables", "schema.canonical_type_name().as_deref() == Some(type_name)", "true"),
            ("ivm_callables", "words <= ivm_abi::entrypoint::MAX_ENTRYPOINT_RETURN_WORDS", "true"),
        ])
        self.check_edits("iroha_data_model/src/smart_contract/entrypoint.rs", [
            ("ivm_callables", "MAX_ENTRYPOINT_RETURN_WORDS: usize = 8192", "MAX_ENTRYPOINT_RETURN_WORDS: usize = 8"),
            ("ivm_callables", 'Self::Blob => "bytes"', 'Self::Blob => "Blob"'),
            ("ivm_callables", "children.reverse();", "();"),
            ("ivm_callables", '.join(", ")', '.join(",")'),
        ])

    def test_nested_return_limits(self):
        self.check_edits("ivm/src/value_record/capture.rs", [
            ("ivm_nested_quote", "gas = gas.saturating_add(schema_bytes as u64);", "();"),
            ("ivm_nested_quote", "gas = gas.saturating_add(32);", "gas = gas.saturating_add(16);"),
            ("ivm_nested_quote", "Header::SIZE + 32 + atoms + pointer_bytes", "Header::SIZE + 32 + atoms"),
            ("ivm_nested_quote", "record_lower_bound > MAX_ENTRYPOINT_RETURN_RECORD_BYTES",
             "record_lower_bound >= MAX_ENTRYPOINT_RETURN_RECORD_BYTES"),
            ("ivm_nested_return", "quote.gas = quote.gas.saturating_add(gas);", "quote.gas = gas;"),
            ("ivm_nested_return", "if norito::canonical_frame_len(&record).map_err",
             "if norito::canonical_frame_len(schema).map_err"),
            ("ivm_nested_return", "charges.as_slice().len() != ledger_count", "false"),
        ])
        self.check_edits("ivm/src/value_record.rs", [
            ("ivm_nested_capture", "self.reserve(envelope_bytes.checked_add(1).ok_or(",
             "self.reserve(envelope_bytes.checked_add(0).ok_or("),
            ("ivm_nested_return", "if max_bytes < MAX_ENTRYPOINT_RETURN_RECORD_BYTES",
             "if max_bytes <= MAX_ENTRYPOINT_RETURN_RECORD_BYTES"),
        ])
        self.check_edits("norito/src/lib.rs", [
            ("ivm_nested_return", "core::encoded_frame_len(value)", "core::encoded_payload_len(value)"),
        ])
        self.check_edits("norito/src/core.rs", [
            ("ivm_nested_return", "write_typed_payload_frame::<T, T, _>(value, writer, default_encode_flags())",
             "write_typed_payload_frame::<T, T, _>(value, writer, 0)"),
        ])
        self.check_edits("ivm/src/value_record/materialize.rs", [
            ("ivm_nested_install", "gas.checked_add(self.pointer_bytes)", "gas.checked_add(0)"),
            ("ivm_nested_install", "Meter::Escrow(available) => available", "Meter::Escrow(_) => u64::MAX"),
            ("ivm_nested_install", "lengths.push_reserved(envelope.len());", "lengths.push_reserved(0);"),
        ])

    def test_nested_return_privacy(self):
        self.check_edits("ivm/spec/syscalls.toml", [
            ("ivm_nested_public", "r14=result-table-base, r15=exact-result-words", "r14=result-table-base"),
        ])
        self.check_edits("ivm/build.rs", [
            ("ivm_nested_public", 'register_window_len(number, "ret", returns, true)',
             'register_window_len(number, "ret", returns, false)'),
            ("ivm_nested_public", "registers.push(10);", "registers.push(11);"),
        ])
        self.check_edits("ivm/src/ivm.rs", [
            ("ivm_nested_public", "SYSCALL_ARGS_6: &[usize] = &[10, 11, 12, 13, 14, 15]",
             "SYSCALL_ARGS_6: &[usize] = &[10, 11, 12, 13, 14]"),
            ("ivm_nested_public", "self.syscall_argument_references_private_memory(self.registers.get(register))",
             "false"),
            ("ivm_nested_public", "if !inputs.contains(&register)", "if true"),
            ("ivm_nested_public", ".binary_search(&address)", ".binary_search(&0)"),
        ])
        self.check_edits("ivm/src/ivm/literal_table.rs", [
            ("ivm_nested_public", "self.pointer_starts.as_deref().unwrap_or(&[])", "&[]"),
        ])
        self.check_edits("ivm/src/private_memory_ranges.rs", [
            ("ivm_nested_public", "self.insert_prepared(range);", "self.remove_prepared(range);"),
            ("ivm_nested_public", "end.min(range.end).saturating_sub(start.max(range.start))", "0"),
            ("ivm_nested_public", "*start < range.end && *end > range.start", "*start == range.start"),
        ])

    def test_nested_return_escrow(self):
        self.check_edits("iroha_core/src/smartcontracts/ivm/host.rs", [
            ("asset_nested_input", "ivm::syscalls::SYSCALL_DEBUG_PRINT\n                | ivm::syscalls::SYSCALL_EXIT",
             "ivm::syscalls::SYSCALL_CALL_CONTRACT | ivm::syscalls::SYSCALL_EXIT"),
            ("asset_nested_input", "if let Some(quote) = response_quote {\n            return Ok(quote);",
             "if let Some(quote) = response_quote {\n            return Ok(0);"),
        ])
        self.check_edits("ivm/src/host.rs", [
            ("ivm_nested_escrow", "if matches!(formula, HostSyscallGasFormula::NumericStaged)",
             "if matches!(formula, HostSyscallGasFormula::ReserveAvailable)"),
        ])
        self.check_edits("ivm/src/ivm.rs", [
            ("ivm_nested_escrow", "self.validate_syscall_privacy(number)?;", "();"),
            ("ivm_nested_escrow", "self.syscall_gas_reserve = quoted;", "self.syscall_gas_reserve = 0;"),
            ("ivm_nested_escrow", "if actual > quoted", "if actual >= quoted"),
            ("ivm_nested_escrow", ".saturating_add(quoted - actual)", ".saturating_add(quoted)"),
            ("ivm_nested_escrow", "self.finalize_syscall_output_privacy(number)?;", "();"),
        ])
        self.check_edits("iroha_core/src/smartcontracts/ivm/host/contract_calls.rs", [
            ("asset_context", "let child_bill = if reserved_gas == 0 { 0 } else { child_spent };",
             "let child_bill = 0;"),
            ("asset_context", "let total_gas = boundary_gas.saturating_add(child_bill);",
             "let total_gas = boundary_gas;"),
        ])

    def test_nested_return_publication(self):
        self.check_edits("ivm/src/host/syscall_context.rs", [
            ("ivm_nested_publish", "record, schema, self, table, arity, gas_limit, pool,",
             "record, schema, self, table, arity, u64::MAX, pool,"),
        ])
        self.check_edits("ivm/src/ivm.rs", [
            ("ivm_nested_publish", "self.gas_remaining = remaining.min(spendable_cap);",
             "self.gas_remaining = remaining;"),
        ])
        self.check_edits("ivm/src/value_record/capture.rs", [
            ("ivm_nested_publish", ".all(|charge| charge.belongs_to(budget))",
             ".any(|charge| charge.belongs_to(budget))"),
        ])
        self.check_edits("ivm/src/value_record/materialize.rs", [
            ("ivm_nested_publish", "schema.word_count() != Some(arity)", "false"),
            ("ivm_nested_publish", "funded_schema_hash(schema, ENTRYPOINT_RETURN_SCHEMA_HASH_DOMAIN_V1, budget)?",
             "funded_schema_hash(schema, ENTRYPOINT_ARGUMENT_SCHEMA_HASH_DOMAIN_V1, budget)?"),
            ("ivm_nested_publish", "validate_return_destination(destination, result_table, arity)?;", "();"),
            ("ivm_nested_publish", "Meter::Escrow(gas_limit),", "Meter::Debit,"),
            ("ivm_nested_publish", "materializer.effect(destination, effect)", "Ok(0)"),
            ("ivm_nested_install", "for child in children[..count].iter().rev()",
             "for child in &children[..count]"),
        ])

    def test_nested_view_restrictions(self):
        self.check_edits("iroha_core/src/executor.rs", [
            ("asset_view", "if descriptor.kind != EntryPointKind::View {", "if false {"),
            ("asset_grants", "EntryPointKind::Kotoage | EntryPointKind::View => Ok(descriptor.authorization.clone())",
             "EntryPointKind::Kotoage | EntryPointKind::Kaizen => Ok(descriptor.authorization.clone())"),
        ])
        self.check_edits("iroha_core/src/smartcontracts/ivm/host.rs", [
            ("asset_view", "self.execution_class = HostExecutionClass::View;",
             "self.execution_class = HostExecutionClass::Contract;"),
            ("asset_view", "self.execution_class.ensure_syscall_allowed(number)?;", "();"),
            ("asset_view", "| ivm::syscalls::SyscallAccess::LedgerWrite", ""),
            ("asset_retain", "self.ensure_view_execution_has_no_effect_artifacts()?;", "();"),
        ])
        self.check_edits("iroha_core/src/smartcontracts/ivm/host/contract_calls.rs", [
            ("asset_nested", ") && !is_view)", ") && false)"),
        ])
        self.check_edits("ivm_abi/src/syscalls.rs", [
            ("asset_view", "| SYSCALL_TRANSFER_ASSET_SCOPED\n", "\n"),
            ("asset_view", "return Some(SyscallAccess::LedgerWrite);", "return Some(SyscallAccess::LedgerRead);"),
        ])

    def test_nested_journal(self):
        self.check_edits("iroha_core/src/smartcontracts/ivm/host.rs", [
            ("asset_journal", "state_writes_len: self.state_access_log.state_writes.len(),", "state_writes_len: 0,"),
            ("asset_journal", "durable_read_paths_complete: self.state_access_log.durable_read_paths_complete,",
             "durable_read_paths_complete: true,"),
            ("asset_journal", "for journal in &mut self.nested_contract_call_journals {",
             "for journal in self.nested_contract_call_journals.last_mut() {"),
            ("asset_journal", ".or_insert_with(|| original.clone());", ".insert_entry(original.clone());"),
            ("asset_journal", "journal.new_read_keys.insert(key.to_owned());", "();"),
            ("asset_journal", "journal.new_write_keys.insert(key.to_owned());", "();"),
            ("asset_journal", "journal.new_durable_read_paths.insert(path.to_owned());", "();"),
            ("asset_journal", "self.insert_access_durable_read_path(&(physical_path));", "();"),
            ("asset_queue", "if !self.default.commit_forwarded_call(default)", "if false"),
            ("asset_admission", "journal.new_durable_read_paths.len()", "0"),
            ("asset_admission", "self.try_reserve_output(preserved_read_items, preserved_read_bytes)",
             "self.try_reserve_output(0, 0)"),
            ("asset_admission", "self.instruction_queue_violation = child_output_violation;",
             "self.instruction_queue_violation = None;"),
        ])
        self.check_edits("ivm/src/host.rs", [
            ("asset_journal", "journal_depth: self.nested_call_journals.len(),", "journal_depth: 0,"),
            ("asset_journal", "checkpoint.journal_depth.saturating_add(1)", "checkpoint.journal_depth"),
            ("asset_journal", "self.pub_output = checkpoint.pub_output;", "();"),
        ])

    def test_signed_attachment_field(self):
        self.check_edits("iroha_core/src/tx.rs", [
            ("asset_custody", "Self::from_verified_payload(tx, &input[1..])",
             "Self::from_verified_payload(other, &input[1..])"),
        ])
        self.check_edits("iroha_version/src/lib.rs", [
            ("asset_custody", "norito::codec::decode_exact_from_slice(payload)",
             "norito::codec::decode_exact_from_slice(raw_for_error)"),
        ])
        self.check_edits("norito/src/lib.rs", [
            ("asset_custody", "core::decode_field_canonical_from_slice::<T>(bytes)?",
             "core::decode_field_canonical_from_slice::<T>(&bytes[1..])?"),
        ])
        self.check_edits("norito/src/core.rs", [
            ("asset_custody", "if require_full_consumption && used != bytes.len()", "if false"),
            ("asset_custody", "prepared_option::option_payload_prefix(bytes, invalid_tag)?",
             "prepared_option::option_payload_prefix(&bytes[1..], invalid_tag)?"),
        ])
        self.check_edits("norito/src/core/prepared_option.rs", [
            ("asset_custody", "0 => Ok((None, 1))", "0 => Ok((None, 0))"),
        ])
        self.check_edits("iroha_data_model/src/transaction/signed.rs", [
            ("asset_custody", "pub attachments: Option<", "pub extra: u8,\n        pub attachments: Option<"),
            ("asset_custody", "let payload = decode_slice_field::<TransactionPayload>(next()?)?;",
             "let payload = decode_slice_field::<TransactionPayload>(bytes)?;"),
            ("asset_custody", "let metadata = decode_codec_field::<Metadata>(next()?)?;",
             "let metadata = Metadata::default();"),
            ("asset_custody", "            attachments,\n        };", "            attachments: None,\n        };"),
            ("asset_custody", "self.payload.attachments.as_ref()", "None"),
            ("asset_custody", "self.payload.instructions()", "other.instructions()"),
        ])

    def test_custody_selection(self):
        self.check_edits("iroha_core/src/executor/executable_source.rs", [
            ("asset_custody", "Executable::ContractCall(call) => Self::ContractCall(call)",
             "Executable::ContractCall(_) => Self::IvmProved"),
        ])
        self.check_edits("iroha_core/src/executor.rs", [
            ("asset_custody", "let transaction = input.transaction;\n        #[cfg(test)]",
             "let transaction = other;\n        #[cfg(test)]"),
            ("asset_custody", "transaction.attachments().is_some_and(|attachments|",
             "transaction.attachments().is_none_or(|attachments|"),
            ("asset_custody", "attachments.actions().iter().any(|action|", "attachments.actions().iter().all(|action|"),
            ("asset_custody", "let mut attachment_custody = if needs_native_custody",
             "let mut attachment_custody = if !needs_native_custody"),
            ("asset_custody", "executable_source::Body::original(transaction.instructions())",
             "executable_source::Body::original(other.instructions())"),
            ("asset_transaction", "custody.contract_host(0, call)", "custody.contract_host(1, call)"),
            ("asset_transaction", "                    attachment_frame,\n                )?;",
             "                    None,\n                )?;"),
            ("asset_transaction", "            trigger_context,\n            attachment_frame,",
             "            trigger_context,\n            None,"),
        ])

    def test_nested_custody_release(self):
        self.check_edits("iroha_core/src/executor.rs", [
            ("asset_custody", "frame.require_original_call(call)", "Ok(())"),
            ("asset_custody", "host.bind_attachment_custody(frame)", "Ok(())"),
        ])
        self.check_edits("iroha_core/src/executor/attachment_custody/host.rs", [
            ("asset_custody", "self.attempt.completed & bit(action.action_index) == 0", "false"),
            ("asset_custody", "self.frames[self.depth].next_child = next;", "();"),
            ("asset_custody", "(start.issued, start.consumed, start.completed)",
             "(start.issued, start.consumed, self.attempt.completed)"),
            ("asset_custody", "if rollback {", "if false {"),
            ("asset_custody", "if !self.finished {", "if false {"),
        ])
        self.check_edits("iroha_core/src/smartcontracts/ivm/host/attachment_lifecycle.rs", [
            ("asset_custody", "owner.require_root_authorization(context, authorization)?;", "();"),
            ("asset_custody", ".exit_child(rollback)", ".exit_child(false)"),
            ("asset_custody", "authority.and(exit)", "authority.or(exit)"),
            ("asset_custody", "owner.with_invocation(&context.contract_subject, visit)",
             "owner.with_invocation(&self.authority, visit)"),
        ])
        self.check_edits("iroha_core/src/smartcontracts/ivm/host/contract_calls.rs", [
            ("asset_context", "self.abort_attachment_attempt();", "();"),
            ("asset_context", "custody.map_err(|error| meter(total_gas, error))?;", "();"),
        ])
        self.check_edits("iroha_core/src/smartcontracts/ivm/host.rs", [
            ("asset_queue", "self.queued.clear();", "();"),
            ("asset_queue", "self.state_access_log.write_keys.clear();", "self.state_access_log.read_keys.clear();"),
            ("asset_queue", "attachment_rollback?;", "();"),
            ("asset_retain", "self.finish_attachment_root()?;", "();"),
        ])

    def test_effect_revalidation_order(self):
        path = "iroha_core/src/smartcontracts/ivm/host.rs"
        source = (self.root / "crates" / path).read_text()
        # Keep both checks, changing only their order on each side of execution.
        root = "            if let Some(authorization) = self.entrypoint_authorization.as_ref() {"
        leaf = "            Self::validate_effect_authorization("
        edits = [("asset_apply", "if !root.is_root()", "if false"),
                 ("asset_apply", "context.contract_alias != authorization.contract_alias", "false"),
                 ("asset_nested", "return state_ref.bound_contract_dispatch_identity_by_address(contract_address);",
                  "return Ok(None);")]
        for begin, end in (("            } = queued;\n", "            match payload {"),
                           ("            // other artifact.\n", "        }\n        if let Some(authorization)")):
            start = source.index(begin + root)
            end = source.index(end, start)
            checks = source[start + len(begin):end]
            a, b = checks.index(root), checks.index(leaf)
            self.assertEqual(a, 0)
            edits.append(("asset_apply", begin + checks, begin + checks[b:] + checks[:b]))
        self.check_edits(path, edits)

    def test_initial_executor(self):
        self.check_edits("iroha_core/src/executor.rs", [
            ("asset_executor", "Self::Initial => Self::execute_initial_instruction(", "Self::Initial => other("),
            ("asset_executor", "if &domain_owner == authority", "if true"),
            # A local refusal must stay a deferral, not an accepted mutation.
            ("asset_executor", "ensure_contract_runtime_permission_mutation_allowed(\n"
             "            &state_transaction.world,", "ignored(\n            &state_transaction.world,"),
            ("asset_executor", "!can_mint_asset(&state_transaction.world, authority, mint.destination())?", "false"),
            ("asset_executor", "!can_transfer_asset(\n                &state_transaction.world,\n"
             "                authority,\n                contract_runtime_context,",
             "!can_transfer_asset(&state_transaction.world, authority, None,"),
        ])
        self.check_edits("iroha_core/src/executor_initial_permission_authority.rs", [
            ("asset_executor", "can_burn_asset_initial(state_transaction, authority, burn.destination())?", "true"),
            ("asset_executor", "if !valid_contract_runtime_subject(world, authority, contract_runtime_context)",
             "if false"),
            ("asset_executor", "if transfer.source().account() == authority", "if true"),
            ("asset_executor", "&& live_subject == Some(authority)", "&& true"),
        ])
        self.check_edits("iroha_core/src/executor/attachment_direct.rs", [
            ("asset_native", "execute_borrowed_instruction(instruction, authority, state)",
             "execute_borrowed_instruction(instruction, other, state)"),
        ])
        self.check_edits("iroha_core/src/smartcontracts/isi/mod.rs", [
            ("asset_native", "handler(instruction, authority, state_transaction)",
             "handler(instruction, other, state_transaction)"),
            ("asset_native", "isi.clone().execute(authority, state_transaction)", "Ok(())"),
            ("asset_native", "Self::AssetDefinition(isi) => isi.execute(authority, state_transaction)",
             "Self::AssetDefinition(_) => Ok(())"),
            ("asset_native", "Self::Asset(isi) => isi.execute(authority, state_transaction)", "Self::Asset(_) => Ok(())"),
            (None, "dispatch_instruction::<UnregisterBox>,", "dispatch_instruction::<UnregisterBox>, // unrelated"),
        ])

    def test_delegated_debit_authority(self):
        self.check_edits("iroha_core/src/executor_initial_permission_authority.rs", [
            ("asset_executor", "CanBurnAsset {\n        asset: asset.clone(),",
             "CanBurnAsset {\n        asset: other.clone(),"),
            ("asset_executor", "CanBurnAssetWithDefinition {\n            asset_definition: asset.definition().clone(),",
             "CanBurnAssetWithDefinition {\n            asset_definition: other.definition().clone(),"),
            ("asset_executor", "let asset = transfer.source().clone();", "let asset = other.clone();"),
        ])
        self.check_edits("iroha_core/src/executor.rs", [
            ("asset_executor", "if authority_has_direct_permission(world, authority, target)?", "if false"),
            ("asset_executor", "&& role.permissions.contains(target)", "&& true"),
        ])
        self.check_edits("iroha_core/src/smartcontracts/isi/asset.rs", [
            ("asset_delegation", "NumericAssetMovementAuthorization::transaction_user(authority, \"asset transfer\")",
             "NumericAssetMovementAuthorization::transaction_user(source_id.account(), \"asset transfer\")"),
            ("asset_delegation", "debit: NumericMovementDebitAuthorization::ExactUser(authority.clone()),",
             "debit: NumericMovementDebitAuthorization::Protocol,"),
            ("asset_delegation", "authorization.authority_policy(state_transaction, &resolved_source)?",
             "authorization.authority_policy(state_transaction, &source_id)?"),
            ("asset_delegation", "actual == &exact_asset || actual == &exact_definition",
             "actual == &exact_definition"),
            ("asset_delegation", "if has_direct || has_role", "if has_direct && has_role"),
            ("asset_delegation", "&resolved_asset_id,\n                &captured_quantity,\n                false,\n"
             "                (\n                    \"ordinary-burn\",",
             "&asset_id, &captured_quantity, false, (\"ordinary-burn\","),
            (None, "fn retail_monetary(authority: &AccountId,", "fn unrelated_retail(authority: &AccountId,"),
        ])

    def test_native_debit_scope(self):
        self.check_edits("iroha_core/src/state.rs", [
            ("asset_debit_scope", "self.resolve_asset_id_for_scope_hint(id, None)",
             "self.resolve_asset_id_for_scope_hint(id, self.current_dataspace_id)"),
            ("asset_debit_scope", "AssetBalancePolicy::Global => AssetBalanceScope::Global,",
             "AssetBalancePolicy::Global => id.scope().clone(),"),
        ])
        self.check_edits("iroha_core/src/read_scope.rs", [
            ("asset_debit_scope", "if definition.balance_scope_policy() != AssetBalancePolicy::DataspaceRestricted",
             "if definition.balance_scope_policy() == AssetBalancePolicy::DataspaceRestricted"),
        ])

    def test_transaction_application(self):
        self.check_edits("iroha_core/src/tx.rs", [
            ("asset_transaction", "let authority = input.transaction().authority();", "let authority = other;"),
            ("asset_transaction", "let authority = tx.authority().clone();", "let authority = other.clone();"),
            ("asset_transaction", "let trigger_sequence = trigger_result?;", "let trigger_sequence = Vec::new();"),
        ])
        self.check_edits("iroha_core/src/executor.rs", [
            ("asset_transaction", "let outcome = Self::execute_contract_invocation(", "let outcome = other("),
            ("asset_transaction", "effects?;\n        result.map_err(Into::into)", "effects?;\n        Ok(())"),
        ])
        self.check_edits("iroha_core/src/state/output_network.rs", [
            ("asset_commit", "Err(ExecutionAttemptError::Rejected(reason)) => Err(reason)",
             "Err(ExecutionAttemptError::Rejected(_)) => Ok(Vec::new())"),
            ("asset_commit", "drop(attempt);\n        return complete_network_rejection(",
             "attempt.apply()?;\n        return complete_network_rejection("),
            ("asset_commit", "journal_overflow || lifecycle_overflow", "journal_overflow"),
            ("asset_commit", "ReservedExecutionOutput::Accepted(row) => (row, !overflow)",
             "ReservedExecutionOutput::Accepted(row) => (row, true)"),
            ("asset_commit", "ReservedExecutionOutput::OutputLimit(row) => (row, false)",
             "ReservedExecutionOutput::OutputLimit(row) => (row, true)"),
            ("asset_commit", "attempt.apply()?;\n    } else {", "drop(attempt);\n    } else {"),
        ])
        self.check_edits("iroha_core/src/state/output_producer.rs", [
            ("asset_commit", "self.transaction.prepare_apply()?;", ""),
            ("asset_commit", "self.transaction.apply_prepared();", ""),
            ("asset_commit", "witness: crate::exec_witness::ExecWitnessOverlay,", ""),
            ("asset_commit", "ProofDedup::Output(\n                        crate::state::TransactionConfig::new(cache),"
             "\n                    )", "ProofDedup::Direct(cache)"),
        ])
        self.check_edits("iroha_core/src/state.rs", [
            ("asset_commit", "} else if !self.execution_effects_allow_apply()", "} else if false"),
            ("asset_commit", "zk_dedup: dedup(&mut fields.zk_dedup),",
             "zk_dedup: transaction_config::ProofDedup::Direct(&mut fields.zk_dedup),"),
            ("asset_commit", "= self.zk_dedup {\n            cache.apply();", "= self.zk_dedup {"),
        ])
        self.check_edits("iroha_core/src/state/transaction_config.rs", [
            ("asset_commit", "self.staged\n            .get_or_insert_with(|| Box::new(self.original.clone()))",
             "&mut *self.original"),
            ("asset_commit", "if let Some(staged) = self.staged {\n            *self.original = *staged;",
             "if let Some(_) = self.staged {"),
        ])


class ControlFlow(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        build_lean_modules("SoraSwap.CodeTrace")
        # The only transfer is in a private function. The fallthrough
        # at the first branch aborts. Both arms need to be covered.
        cls.pool = code(0x40000002, ABORT, 0x46010002, RET, TRANSFER, RET)
        cls.router = code(CALL, RET)

    def test_joined_call_and_source(self):
        src = projection(self.pool, self.router)
        self.assertIn("theorem instructionCoverage", src)
        self.assertIn("`instructionCoverage", src)
        self.assertIn("`instructionTrace", src)
        check_bundle(src, ROOT / "formal")
        # These are new certificates for changed programs. Even a correct
        # control-flow analysis must fail the separate source-plan check.
        for pool, router in ((code(RET), self.router),
                             (code(ABORT, TRANSFER, RET), self.router),
                             (self.pool, code(TRANSFER, RET)),
                             (code(0x60000022, TRANSFER, RET), self.router)):
            with self.subTest(pool=pool[-8:], router=router[-8:]):
                with self.assertRaisesRegex(ValueError, "Lean asset access check failed"):
                    check_bundle(projection(pool, router), ROOT / "formal")

    def test_read_only_and_unauthorized_roots(self):
        # A correct execution certificate cannot authorize a view, or
        # an ordinary administrator, to write via a helper or an import.
        source = projection(self.pool, self.router)
        for name in (POOL, ROUTER):
            for flags in ("false, .assetOps", "true, .admin"):
                with self.subTest(name=name, flags=flags):
                    key = f'"{name}.main", '
                    changed = source.replace(key + "true, .assetOps", key + flags, 1)
                    self.assertNotEqual(source, changed)
                    with self.assertRaisesRegex(ValueError, "Lean asset access check failed"):
                        check_bundle(changed, ROOT / "formal")

    def test_corrupt_certificates(self):
        src = projection(self.pool, self.router)
        # Check both directions of the certificate. An extra bit cannot
        # supply its own path, and an invalid continuation cannot be hidden.
        for before, after in [
            ("def labels1 : Nat := ", "def labels1 : Nat := 0 * "),
            ("(44,[2, 4])", "(44,[1, 4])"),
            ("(44,[2, 4])", "(44,[2, 3])"),
            ("⟨\"main\",0,1⟩", "⟨\"main\",0,3⟩"),
            ("⟨\"main\",0,1⟩", "⟨\"main\",16,1⟩"),
            ("480001006000002c", "4800010060000023"),
        ]:
            with self.subTest(edit=before):
                self.assertIn(before, src)
                with self.assertRaisesRegex(ValueError, "Lean asset access check failed"):
                    check_bundle(src.replace(before, after, 1), ROOT / "formal")

    def test_closed_decoder(self):
        # The second instruction is unreachable. The all-PC check still
        # rejects debug calls, private input, unknown opcodes and indirect jumps.
        bad = [0x60000000, 0x60000003, PRIVATE, 0x620000FD, 0x62FE0003,
               0x60000024, 0x600000A0, 0x61000000, 0x48000200, 0x46020001]
        checks = ["import SoraSwap.CodeFlow", "open SoraSwap.CodeFlow"]
        for w in bad:
            value = HALT + (w << 32) + (RET << 64)
            checks.append(f"example : check ⟨3,{value}⟩ 0 2 = false := by decide +kernel")
        checks += [
            "example : decode 7 0x60abcd2c = .host 0x2c := by decide +kernel",
            "example : decode 7 0x6201014a = .host 0x1014a := by decide +kernel",
            "example : decode 2 0x4600fffe = .jump 0 := by decide +kernel",
            "example : decode 1 0x4600fffe = .bad := by decide +kernel",
            "example : decode 1 0x410102ff = .branch 0 := by decide +kernel",
            "example : check ⟨1,0x46000001⟩ 0 0 = false := by decide +kernel",
            "example : check ⟨1,0x46010000⟩ 0 0 = false := by decide +kernel",
            "example : check ⟨1,0x46000000⟩ 0 0 = true := by decide +kernel",
            "example : check ⟨2,0x600000fd49000000⟩ 0 0 = false := by decide +kernel",
        ]
        check_bundle("\n".join(checks), ROOT / "formal")

    def test_generator_and_review(self):
        for word in (0x4600FFFF, 0x40000002):
            with self.assertRaisesRegex(ValueError, "out of bounds"):
                flow.image(1, POOL, code(word, RET))
        self.assertEqual(flow.outgoing(3, 0x4601FFFD), (0, 4))
        self.assertEqual(flow.outgoing(1, 0x410000FF), (2, 0))
        self.assertEqual(flow.outgoing(1, 0x62000004), ())
        self.assertEqual(flow.service(0x60ABCD2C), 44)
        self.assertEqual(flow.service(0x6201014A), 0x1014A)
        with patch.object(flow, "fragments", return_value={"decode": "changed"}):
            with self.assertRaisesRegex(ValueError, "review Iroha C10"):
                flow.review(ROOT)
        with self.assertRaisesRegex(ValueError, "embedded entrypoints"):
            flow.projection(Images({POOL: {"artifact_hex": self.pool.hex()}}, {POOL: []}),
                            None, {}, [])


if __name__ == "__main__":
    unittest.main()
