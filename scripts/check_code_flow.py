# SPDX-License-Identifier: Apache-2.0
"""Supply witnesses for checking control flow against the source asset plans.

The generator computes a least fixed point and shortest paths. Lean need
not trust either algorithm. It fetches each word from the original image,
checks every successor and verifies a path for every positive result.
"""
from __future__ import annotations

from collections import deque
from dataclasses import dataclass
from hashlib import sha256
from pathlib import Path
import re
import struct

import check_asset_access as access
import code_header
import c10_header
from check_exact_pips import functions, single
from verify_contract_proofs import Images, ROOT, Snapshot

BITS = {0x2C: 1, 0x22: 2, 0x23: 4, 0x20: 8, 0xA9: 16}


# Limit drift checks to the actual C10 decoder, the relevant execution
# cases, metadata and publication layout, queue delivery and syscall IDs.
ABI_REVIEW = {
    "asset_dispatch": "e5bf737a7b243408cb374629b495cfca2cf9ea87ed321e024b9c5f35f13aaac9",
    "asset_prepare": "0c9cdcda4c4b780976a644372ea28288c39282429fe0a01977f73d05010acec3",
    "asset_pricing": "9dde32773874ce84706f2b394f964935ab51625a3c3dff627323fc3a9cd21fd3",
    "asset_pointers": "497a241996141611a8f64969e7af9e0488f7047147bd86ef54656905ea266e2c",
    "asset_quantity": "3155ed754982570c848346e39995f9158087127caed011aad72f183d67bb2b53",
    "asset_scope": "249e44a97bddae7ae910d2df87bda9298d223ac79075527bd0e1da6b56a6b3e9",
    "asset_model": "2d8bcb209b91f83d3aa06af20ffe6969fbf9caacf50a05edb3fd097d91d099c4",
    "asset_queue": "250e7b8470f452970485e0cfaf2f42d804732bf476baf0d2d89bd02bc4d27016",
    "asset_admission": "b40e4b42d19d6f32832813b68e329191e5fda9b07f8401be91c50312fa228400",
    "asset_journal": "8640d7ad3098c8727b4aa17f3795ad925c10765b901db5e8161f27eab23bd0d6",
    "asset_context": "95d1a7a90e70d56a6fc704a8ad108c7c33542f64a39c8a539cc0604e3f3c1665",
    "asset_grants": "ffeeda1b7b09d4b2657c06e891a4c87508abdb6d3ca31d604231721ecac92242",
    "asset_tokens": "59ed49262cd9dbb3ce3acb44b1a87558415d36d4639a0b1b4470247b8686ec25",
    "asset_network": "fbbea3ae9a28bfbf20a819794ec340a79d62a9935bb369c30a9d300ef2561877",
    "asset_completion": "6a205983c145fae60bfc783699b7888b7f18fbff34472fafc32af06583445170",
    "asset_address": "221cf947e33a63231c56b5813c7d09f27822909a567cf296e7d7025ff76422d3",
    "asset_identity": "71668f2c41687fc72f12ce3af30fab9f50c74574810a8d3c0f8c8180f16a0ea8",
    "asset_root_scope": "37aeae5a266131ca03e9f2b111b72719bfddeb274c4c88b3523da1d9ec30b1a8",
    "asset_lifecycle": "1efd676a5626de31cd53e2f56dab765ac1607cce89a0b0a8adb0f1d2f700ccd4",
    "asset_profile": "b4226c075a2b04847381da7ecef25d9c87ec06bead3884940119051ed24b3696",
    "asset_manifest": "1187cc8a444a9347c70e8c87ed87a55f4c4726bb9e3d3e0e7f28a83523536d67",
    "asset_declarations": "85208083dab5d949dedd788ad2cdc1a485873c528c013ff1581cf68d55bc674c",
    "asset_projection": "144350b3eb1932051686a75f7a7e0d1e9253c98e9ed43fee8b073f6c04e62c0b",
    "asset_state_types": "1ba7d3dfe9421111811303b7e4e30ca3e749aebe049ef0ba816d77c3c2f91827",
    "asset_state_names": "91e272ca1ce41e900dbca8136395387202a901533078d7a62fcd3e94ae2b3b2d",
    "asset_signing_frame": "89e6b47c0a9cbe4542c994b822155f584918b2070da03ae166d30551522fbd28",
    "asset_registration": "7f06c011d1838e854814081618c8b9f57b22678b6479e5e1f1c718afdab41ff1",
    "asset_publisher": "65d0bada6fa355f518beb5fa698d9733053ddaa49abb1d44f18eba65370e4f75",
    "asset_selectors": "c0782fdb90f261aa46041c204db3e0a0bc2b3d95d9a464d84c4678244b14494b",
    "asset_nested": "d95458bfdb18edff7eded4716b596bcd64db70b6460796c425b05cf8e07d3c79",
    "asset_nested_input": "1478dc2d9de1a37bfdf65039fc5c74736a5f348e1b8e5624f2cb2b1c0513067a",
    "asset_view": "16872ef065768392d0ada60129546ba88d467014b81c6f73dc7931ef75035b1a",
    "asset_custody": "71c00844b7b45b14de0acc6e51d9dd251c2a00a7568952553727e7aa3c7fb8aa",
    "asset_retain": "8404bd32b02ec9813ce3f24e1b5327441deb49dc740a598a24c98e18b15605c6",
    "asset_apply": "63de62300490170be896cb5c6252919083615674fda52873b8eb413297c5d0eb",
    "asset_executor": "448550bff3dcb5c2d3161a5999039c0039938fac3229501b8ebeb4fd53aa69ef",
    "asset_delegation": "5b7be326e560433bbebcfaa94e2bb9696ceff7e647312db42764ebe75f670ef7",
    "asset_debit_scope": "9cdeced1944363312a6db9b8fb3102f046ad576afa93b70dd569e9a005481d18",
    "asset_native": "afc4d81a1c0bf37e385f488f24ae44af74f64d232d047b23408d932136fbaaea",
    "asset_transaction": "37dd242ff43e61e391f6a03a9a7b6e7606943fcf9a4bd93971f61a10d4766d86",
    "asset_commit": "9aebb20476f9309be0ecab63855f4b9d7f775ce8f3f589c25e922950df3e13f4",
    "context": "4406db46bf084fd12aeff659df2f407a90e138ad8bb6ae641c4859edb37624f0",
    "principal": "62d9a6936eab94b07c20406eb4554f92d13d22de61d6cfc26635103a12c1973a",
    "binding": "cffafa358d49995b6f8c5c375f200d88f8731efd4870f450c754a724a54d13f8",
    "queue": "d7aad55f0625847513fabf66a46b2bd0125c31071aab25243ad1edde62c7edba",
    "calls": "06ef74fe8146f41e314adc27be162bf5c096a9baea53450ec3809bb3417590c1",
    "opcodes": "c17f5c936b3946747992304e6179581341fdb26d9558311eb281e8e81d3e034a",
    "decode": "c69db540e6ea9a16bdcc4900e92c84dd6f59f0c2ded6b881a9b4e2f518dfd70e",
    "sections": "64ff3d5d1cd5b1402577af2be737c8eedb65587d95c3631b859c9347c90fa2e9",
    "control": "4ec840811f4d04788c5f1dc97038fedd4736bdc9cf6ec437cebc9ffa992bc379",
    "ivm_fetch": "44a0a0fc30470a3fd0a5407b650466195d46e649675741aea1fb4f0c7cf4d6f6",
    "ivm_entry": "b64f0b84e60bdc26a1a54312132a02e2afd2d091225a757ec998a27095fff7c7",
    "ivm_registers": "811edafc383fae52be176a527b01e80fcc61e775a161f607169ea8ffab711855",
    "ivm_dispatch": "64b7a9977643fd0cf92727f6c829b9e3f98d69d2abacbc5748019a43596d3afc",
    "ivm_asset_quote": "a4c1c0bc124fab9d3916ecbcb27616b5b01b741b1e72667fa794e10b120c7526",
    "ivm_control": "69aa0f2f5fe8a6d0e0cf820a16bdbf871f8194e4b189f453093cb9ac4551a888",
    "ivm_returns": "4fb755acd23c31e52b4e742af243dc2c151b1505160b30f17f3a6687a445f970",
    "ivm_bitmap": "295c7c2674c0d3589870dc6cf21d8c8e26b4b97fa66b9d280e7ab93891f35f0e",
    "ivm_frames": "4b004508f6221b27cd8c29013143ecc66854643d624f59300a49f5692ea2e45c",
    "ivm_scrub": "8e215cf5b134a101f6d70999f63525e111c25f292c6fe204fdadad0bdccb1f5b",
    "ivm_tags": "85b22206b996cb61c0588f8d8615ec4f3c2944ddf3d040e81d94a994d2719d56",
    "ivm_private_transport": "49c42e82c65dffd3436c2fc7bb576827ccf481b1fdf1c16c5bd99b5f798e3af6",
    "ivm_private_padding": "1f49e62f3248b8510c977197de210a528c6458b05e0bf1c2f06577554ba2f8d6",
    "ivm_private_quote": "b09672da5b33094e8a171609423ffd8a165b63723432dd3b869b5ac6a37d7f8a",
    "ivm_output_reset": "dda49306ce1094ee54f2654b753dd2285058b981d2e5b3745cda3fbbb0d40c3b",
    "ivm_access": "a73517cc090ad92b430229a956fde5a51fa8ab668316c5157583dcc44a0fbed4",
    "ivm_results": "04e5284820cd9ae3ed3683ec73815e9201d0cc66db226945bef7653ee5ec8aaa",
    "ivm_stack": "01ca0d9ef8f3702c0ef06745ab8a37823212797cba284e90c7703481627d423e",
    "ivm_spills": "5959e2143bd29cedc75e353cabd8ec48c733a7e6d78f67166742b3e08592e7c7",
    "ivm_argument_plan": "a1dd553c1c4e89819bf3a6e671fd152917a449671290af77e65363f560cd4b9b",
    "ivm_argument_storage": "a8aa012ba03961ef5d329e49e9053ac447136f1dcf5aae1b1fcb85fee07e94ea",
    "ivm_argument_read": "5f2d5308d3f332a11647f3ffea7deb27a4571ed6c44655d7632f7e2cae6e8788",
    "ivm_argument_host": "43f62b4c10b385c2fcd6a89a1c1d19f10441860c9f187da303dc4db56cf57a5f",
    "ivm_nested_read": "25190285a1d27bde7099ad0d27a6bfa284dd058fce9bf1def663d7bb1a8b910d",
    "ivm_nested_quote": "7511737b7b55edcd4510fd959053d72aba8a07b787e2c6a1e0f410620344f3e9",
    "ivm_nested_capture": "04a01d0954d61a21bfa2935089750b3f097772a694f4ac4f18acbd3b334de06c",
    "ivm_nested_install": "6c5231fbcf3118c8ebc63a9fe86c019a42dcab4423736b344c8ee8f1ac6646ed",
    "ivm_nested_return": "b80441511f3be767c20fa51dcedae8237407cd0de6e208e80907ce783829198e",
    "ivm_nested_escrow": "3a4cf343dbfcee0c98405b370a13d7f730458a76d303d1c2fbe9b3396f66b2b0",
    "ivm_nested_public": "03681b14d2008aaa00b031ca6c319ab08ee26500279467d47861a988fa45f064",
    "ivm_nested_policy": "2e82fde8414d4632f53d9404df36534f99437f4e86d21da55c0a3705980aa8fd",
    "ivm_nested_mode": "ed1cae622b03f0b058fec37a737d08f4800571d36593d7f50956a2674232dd3b",
    "ivm_nested_regions": "b7502ce887bffa73cbe7c109bdbda36672fc66a988aff09c3f40e216b7d7ee3d",
    "ivm_nested_publish": "b42974f71f323d3185c31aa7cbd2e84e3276ad5a9827839ba0bb67f5a24cac12",
    "ivm_tables": "a2072ea25415660f040cba54542bab616aa2e7ce0d6ba087d4134c9cfde700f9",
    "ivm_alu": "a28c49691a7bd5118aecdd865f621ab6c2fd8da260ef413e52ea430816065fd6",
    "ivm_literals": "26047402900b3bb42b63825ce452efcddcb3d88f88732181b17821c428d84124",
    "ivm_cs1": "204ebe55ea47e7d2dc8a80b8b227afc7d361847487e30afa7bd8ac0c8cbff6d0",
    "ivm_widths": "4b69607adf3311c52c12e4d70f7bb5884c59c8357c0ec3e4a1d93990f79a8b0a",
    "ivm_callables": "3736717691104d7a8425343828c373c56eeca958244f8a804cafaf790963794f",
    "abort": "c7727139218d2e207a6640c23e13c8a7339fe83abefc7eee950807da91c50d24",
}


def nested_call_fragments(vm: Path, machine: str, calls: str, context: str,
                          entrypoint: str) -> dict[str, str]:
    """Follow CALL_CONTRACT across both VMs and the quote path shared with asset calls.

    These calls bypass the browser record decoder. Both directions share the
    atom collector and the materializer but have separate schema and gas checks.
    General Norito serialization and the backing allocator remain dependencies.
    """
    host = (vm / "host.rs").read_text()
    quote = (vm / "host/syscall_quote.rs").read_text()
    gas = (vm / "gas.rs").read_text()
    pointers = (vm.parents[1] / "ivm_abi/src/pointer_abi.rs").read_text()
    digest = (vm.parents[1] / "iroha_crypto/src/hash.rs").read_text()
    records = (vm / "value_record.rs").read_text()
    capture = (vm / "value_record/capture.rs").read_text()
    materialize = (vm / "value_record/materialize.rs").read_text()
    schema = single(entrypoint, r"^impl EntrypointArgumentSchemaV1 \{.*?^\}$")
    value = single(entrypoint, r"^impl EntrypointValueTypeV1 \{.*?^\}$")
    return {
        # Both descriptor quotes and paid capture use the live VM's register
        # geometry and pointer policy. c10_header checks validate_tlv_bytes,
        # ivm_argument_read checks provenance and the allowlist, and calls
        # includes the two private syscall IDs as well as 0xA9.
        "ivm_nested_policy": "\n".join([
            single((vm / "parallel.rs").read_text(), r"^pub const REGISTER_COUNT: [^\n]+;$"),
            single(quote, r"^    pub\(super\) fn check_register_index\(.*?^    \}$"),
            *functions(quote, "syscall_quote syscall_policy abi_version code_hash contract_interface", methods=True),
            *functions(machine, "syscall_policy abi_version code_hash contract_interface", methods=True),
            single(pointers, r"^pub enum PointerType \{.*?^\}$"),
            *functions(pointers, "from_u16", methods=True),
            single(pointers, r"^impl PointerPolicyGuard \{.*?^impl Drop for PointerPolicyGuard \{.*?^\}$"),
            single(digest, r"^    pub const LENGTH: [^\n]+;$"),
            single(digest, r"^    pub fn new\(bytes: .*?^    \}$"),
            single(digest, r"^type Blake2b256 = [^\n]+;$"),
            *functions(digest, "finalize_blake2b"),
            *functions(digest, "prehashed", methods=True),
            single(digest, r"^impl From<Hash> for \[u8; Hash::LENGTH\] \{.*?^\}$"),
        ]),
        "ivm_nested_read": "\n".join([
            *functions(quote, "ensure_public_register public_register quote_tlv_payload_len_at "
                       "validate_return_destination", methods=True),
            *functions(context, "public_register quote ensure_owned_heap_range ensure_public_memory "
                       "ensure_owned_public_tlv_range ensure_owned_tlv_range load_u64 public_tlv "
                       "tracked_public_bytes inspect_public_bytes", methods=True),
            *functions(machine, "ensure_owned_public_tlv_range load_u64", methods=True),
            *functions(host, "parse_tlv_header quote_tlv_header_at validate_quoted_tlv_range "
                       "quote_any_tlv_at quote_tlv_payload_len_at"),
            *functions(materialize, "validate_return_destination"),
        ]),
        # ivm_fetch and ivm_dispatch bind the base debit. The four direct
        # calls follow the ReserveAvailable cases pinned in ivm_nested_escrow.
        # Registration, mint and burn probe every nonzero argument, using
        # the header and range checks in ivm_nested_read, before reserving.
        "ivm_asset_quote": "\n".join([
            single(gas, r"^pub fn cost_of\(.*?^    match wide_op \{$"),
            single(gas, r"^        wide::system::SCALL => [^\n]+,$"),
            single(host, r"^        return Some\(HostSyscallGasFormula::ReserveAvailable\);\n"
                         r"(.*?^        return Some\(HostSyscallGasFormula::ConservativeEnvelope\);$)"),
            *functions(quote, "check_public_inputs conservative_syscall_gas_quote", methods=True),
            *functions(host, "conservative_syscall_gas_quote"),
            # ivm_nested_quote covers the shared input multiplier. The
            # two region capacities are in ivm_access.
            *(single(gas, rf"^pub const CONSERVATIVE_SYSCALL_{name}: [^\n]+;$")
              for name in ("GAS_BASE", "RESPONSE_MULTIPLIER")),
        ]),
        "ivm_nested_quote": "\n".join([
            *(single(gas, rf"^pub const {name}: [^\n]+;$") for name in
              ("G_CALL_CONTRACT", "SYSCALL_GAS_PER_BYTE", "CONSERVATIVE_SYSCALL_INPUT_MULTIPLIER")),
            *functions(gas, "syscall_byte_gas"),
            *functions(quote, "remaining_gas reserve_available_syscall_gas_at_least "
                       "reserve_available_syscall_gas", methods=True),
            *functions(host, "reserve_available_syscall_gas_at_least preflight_reserved_syscall_gas"),
            *functions(context, "syscall_reserved_gas", methods=True),
            *functions(machine, "remaining_gas syscall_reserved_gas debit_gas", methods=True),
            *functions(capture, "table quote_value_record meter_quote_error quote_argument_record"),
        ]),
        "ivm_nested_capture": "\n".join([
            single(entrypoint, r"^pub const ENTRYPOINT_ARGUMENT_SCHEMA_HASH_DOMAIN_V1: .*?;$"),
            *(single(entrypoint, rf"^pub const {name}: .*?;$") for name in
              ("MAX_ENTRYPOINT_ARGUMENTS", "MAX_ENTRYPOINT_ARGUMENT_TYPE_NODES", "MAX_ENTRYPOINT_ARGUMENT_TYPE_DEPTH",
               "MAX_ENTRYPOINT_BOUNDARY_BYTES", "ENTRYPOINT_RETURN_TLV_ENVELOPE_BYTES_V1",
               "MAX_ENTRYPOINT_RETURN_RECORD_BYTES")),
            single((vm.parents[1] / "iroha_data_model/src/transaction/executable.rs").read_text(),
                   r"^pub const MAX_CONTRACT_ARGUMENT_RECORD_BYTES: [^\n]+;$"),
            single(entrypoint, r"^    pub const fn is_pointer\(.*?^    \}$"),
            *functions(schema, "validate word_count word_count_unchecked", methods=True),
            *functions(value, "analyze validate word_count", methods=True),
            single(capture, r"^pub\(super\) fn funded_schema_hash<.*?^\}$"),
            *functions(capture, "capture_argument_record_funded"),
            *functions(records, "context public_scalar reserve reserve_atom reserve_pointer copy_pointer",
                       methods=True),
            # An earlier arm of the traversal could consume a flat leaf.
            *functions(records, "decode_canonical expected_pointer_type validate_pointer_payload "
                       "collect_leaf_from_words collect_node"),
        ]),
        "ivm_nested_install": "\n".join([
            single(capture, r"^impl CapturedArgumentRecord \{.*?^    pub fn get\(.*?^    \}$"),
            *functions(materialize, "widths walk install_captured_arguments install_empty_captured_arguments"),
            single(materialize, r"^impl Quote \{.*?^\}$"),
            single(materialize, r"^impl Materializer \{.*?^\}$"),
            # ivm_tables and ivm_returns cover retention and one-shot use.
            *functions(calls, "validate_captured_root_schema", methods=True),
            *functions(context, "run_child", methods=True),
        ]),
        # asset_context pins the host from run_child through finalization.
        # ivm_returns and ivm_results authenticate the completed root table.
        # Capture reads that table again using the live schema traversal.
        "ivm_nested_return": "\n".join([
            single(entrypoint, r"^pub const ENTRYPOINT_RETURN_SCHEMA_HASH_DOMAIN_V1: .*?;$"),
            *(single(entrypoint, rf"^pub enum EntrypointValue{name}V1 \{{.*?^\}}$")
              for name in ("Kind", "TypeNode")),
            *(single(entrypoint, rf'^#\[norito_schema\(name = "iroha_data_model::smart_contract::entrypoint::'
                                 rf'Entrypoint{name}V1"\)\].*?^\}}$')
              for name in ("ValueType", "ValueAtom", "ReturnRecord")),
            *functions((vm / "sum.rs").read_text(), "entrypoint_return_is_error"),
            *functions(records, "return_node_child_count"),
            *functions(capture, "quote_completed_return_record capture_completed_return_funded "
                       "capture_value_record_funded"),
            # The quote measures the framed value schema. The funded
            # collector separately measures the full typed record. The
            # shared encoded_frame_len is pinned in asset_signing_frame.
            *functions((vm.parents[1] / "norito/src/lib.rs").read_text(), "canonical_frame_len"),
            *functions((vm.parents[1] / "norito/src/core.rs").read_text(), "write_canonical_to_writer"),
            *functions(records, "handle_decode_error"),
            *functions(records, "into_nested_vm_error", methods=True),
        ]),
        # The reserved syscall debits the entire quote before entering the
        # host. The quote includes the available child allowance. After the
        # return copy, only the unused portion can be refunded.
        "ivm_nested_escrow": "\n".join([
            single((vm.parents[1] / "ivm_abi/src/syscalls.rs").read_text(),
                   r"^pub const fn is_numeric_v1_syscall\(.*?^\}$"),
            single(host, r"^pub const fn registered_host_syscall_gas_formula\(.*?"
                         r"^            \| syscalls::SYSCALL_CALL_CONTRACT\n.*?"
                         r"^        return Some\(HostSyscallGasFormula::ReserveAvailable\);$"),
            *functions(host, "host_syscall_metering_spec require_host_syscall_metering_spec"),
            *functions(machine, "require_registered_syscall_metering resolve_syscall_metering"),
            *functions(machine, "execute_syscall execute_syscall_with_register_log execute_reserved_syscall",
                       methods=True),
        ]),
        # Publication reuses the caller's result table and allocates fresh
        # pointer envelopes. ivm_nested_install pins walk, Quote and Materializer.
        "ivm_nested_publish": "\n".join([
            single(capture, r"^impl CapturedValueRecord \{.*?^    pub fn get\(.*?^    \}$"),
            *functions(context, "publish_child_return set_syscall_spendable_gas", methods=True),
            *functions(machine, "set_syscall_spendable_gas", methods=True),
            *functions(materialize, "transfer_return_record_funded"),
        ]),
    }


def execution_fragments(vm: Path, resolved: str) -> dict[str, str]:
    """Ordinary strict-return execution of a prepared contract.

    Keep the runtime fetch and branch decisions separate from the symbolic
    executor's control pin. The review assumes faithful cache, memory and
    observer implementations, and does not establish that a step succeeds.
    """
    machine = (vm / "ivm.rs").read_text()
    registers = (vm / "registers.rs").read_text()
    calls = (vm / "call_runtime.rs").read_text()
    frames = (vm / "call_frame.rs").read_text()
    stack = (vm / "contract_return_stack.rs").read_text()
    prepared = (vm / "prepared.rs").read_text()
    memory = (vm / "memory.rs").read_text()
    abi = vm.parents[1] / "ivm_abi/src"
    directory = (abi / "metadata/literal_table.rs").read_text()
    literals = (vm / "ivm/literal_table.rs").read_text()
    ranges = (vm / "private_memory_ranges.rs").read_text()
    storage = (vm / "private_memory_ranges/storage.rs").read_text()
    template = (vm / "ivm/runtime_template.rs").read_text()
    signatures = (vm.parent / "build.rs").read_text()
    syscalls = (vm.parent / "spec/syscalls.toml").read_text()
    host = (vm / "host.rs").read_text()
    default_host = single(host, r"^impl IVMHost for DefaultHost \{.*?^\}$")
    private_input = (abi / "private_input.rs").read_text()
    numbers = (abi / "syscalls.rs").read_text()
    limits = (abi / "call.rs").read_text()
    permissions = (abi / "error.rs").read_text()
    entrypoint = (vm.parents[1] / "iroha_data_model/src/smart_contract/entrypoint.rs").read_text()
    layouts = (vm / "call_runtime/layouts.rs").read_text()
    owner = single(frames, r"^impl CallFrameMemory \{.*?^\}$")
    bitmap = single(frames, r"^impl InitializedRegion \{.*?^\}$")
    policy = (vm / "stack_policy.rs").read_text()
    config = single(machine, r"^impl IvmConfig \{.*?^\}$")
    cache = (vm.parents[1] / "iroha_core/src/smartcontracts/ivm/cache.rs").read_text()
    arguments = (vm / "argument_record.rs").read_text()
    context = single((vm / "host/syscall_context.rs").read_text(), r"^impl SyscallContext for IVM \{.*?^\}$")
    pointers = (abi / "pointer_abi.rs").read_text()
    cursor = (vm / "ivm/input_cursor.rs").read_text()
    install, run = functions(machine, "install_program run_with_host_ref", methods=True)
    ordinary = single(run, r"^                    instruction::wide::arithmetic::ADD => \{.*?"
                           r"(?=^                    instruction::wide::control::)")
    return {
        **nested_call_fragments(vm, machine, calls, context, entrypoint),
        # Instruction PCs in the executable suffix are relative byte offsets.
        # The installed code region also contains the prefix after the header.
        "ivm_fetch": "\n".join([
            *functions((vm / "contract_artifact.rs").read_text(), "prepare_shared_verified", methods=True),
            *functions(prepared, "from_parts code_region instruction_entry_pc prepared_program", methods=True),
            single(machine, r"^const WIDE_INSTRUCTION_LEN: [^\n]+;$"),
            *functions(machine, "validate_instruction_word validate_prepared_instruction_bytes "
                       "prepare_instruction_stream"),
            single(machine, r"^impl PreparedOp \{.*?^\}$"),
            *functions(machine, "prepare_ops from_prepared_ops op_at contains_pc prepared_contains_pc "
                       "fetch_instruction", methods=True),
        ]),
        # Named root selection uses asset_selectors. The nested caller's
        # set_program_counter handoff is already part of asset_nested.
        "ivm_entry": "\n".join([
            *functions(machine, "load_prepared load_prepared_with_koto_test_capability "
                       "set_program_counter", methods=True),
            single(memory, r"^    pub const HEAP_START: [^\n]+;$"),
            single(install, r"^        let code_len = .*?^        if code_len > .*?^        \}$"),
            single(install, r"^        self\.contract_interface = image\.contract_interface;.*?"
                            r"^        self\.pc_alignment = [^\n]+;$"),
            *functions(memory, "load_code set_code_length code_len", methods=True),
            single(resolved, r"^        if let Some\(entrypoint_pc\) = contract_call_context\.entrypoint_pc "
                             r"\{.*?^        \}$"),
            *functions(calls, "callable_index", methods=True),
        ]),
        # Register zero starts at zero. Reads see the stored word and both
        # ordinary and observed writes must preserve register zero.
        "ivm_registers": "\n".join([
            single(registers, r"^        let gpr = \[[^\n]+\];\n        let tags = [^\n]+;$"),
            single(registers, r"^        Ok\(Registers \{\n            gpr,.*?^        \}\)$"),
            *functions(registers, "reset_to_zero restore_from_template get get_observed set set_observed "
                       "tag set_tag set_tag_observed", methods=True),
            *functions(machine, "register set_register ensure_public_register", methods=True),
        ]),
        "ivm_dispatch": "\n".join([
            *functions(machine, "run_with_host", methods=True),
            single((vm / "ivm/engine.rs").read_text(), r"^pub\(super\) fn run\(.*?^\}$"),
            single(run, r"^        self\.halted = false;.*?^            self\.begin_root_call\(host\)\?;$"),
            single(run, r"^                if unlikely\(self\.halted .*?"
                        r"^                    instruction::wide::system::SCALL => \{.*?^                    \}$"),
            # Keep the fallthrough of each arithmetic and memory arm, without
            # tying the control projection to its computed arithmetic value.
            *(line for line in ordinary.splitlines() if re.search(
                r"instruction::wide::\w+::\w+ =>|self\.(?:pc|set_program_counter|halted|contract_return)|"
                r"\b(?:continue|break);", line)),
            single(run, r"^            if let Some\(error\) = self\.contract_abort_error\.clone\(\) \{.*?"
                        r"^                Ok\(\(\)\)\n            \}$"),
        ]),
        # All conditional branches, JALR, JAL, JMP and JALS plus HALT.
        # Only a validated outer JALR completes the strict invocation.
        "ivm_control": single(run, r"^                    instruction::wide::control::\w+ => \{.*?"
                                   r"(?=^                    _ => \{)"),
        "ivm_returns": "\n".join([
            *(single(calls, rf"^    pub\(super\) fn {name}\(.*?^    \}}$")
              for name in ("begin_root_call", "begin_child_call", "finish_call")),
            *functions(calls, "validate_call_tables call_result_word_count", methods=True),
            *functions(machine, "preflight_contract_return push_contract_return", methods=True),
            *functions(stack, "push_reserved pop clear deref", methods=True),
            *functions(frames, "finish completed_word_count", methods=True),
        ]),
        # One bit per guest byte, relative to the active stack or result
        # region. Assume the allocator supplies the requested zeroed bytes.
        "ivm_bitmap": "\n".join([
            single(frames, r"^impl Region \{.*?^\}$"),
            *functions(bitmap, "bitmap_bytes initialized record_write offsets", methods=True),
            single(bitmap, r"^        let bytes = Self::bitmap_bytes[^\n]+;$"),
            single(bitmap, r"^        let bits = match lease \{.*?^    \}$"),
            *functions(frames, "bitmap_spans"),
        ]),
        # Stack ownership and caller tables. The schema analyzer and the
        # allocation of backing storage are separate dependencies.
        "ivm_frames": "\n".join([
            *(single(limits, rf"^pub const {name}: [^\n]+;$")
              for name in ("CALL_WORD_BYTES_V1", "MAX_CALL_WORDS_V1", "MAX_CALL_FRAME_BYTES_V1")),
            single((abi / "entrypoint.rs").read_text(), r"^pub use iroha_data_model::smart_contract::[^\n]+;$"),
            single(entrypoint, r"^pub const MAX_ENTRYPOINT_ARGUMENT_WORDS: [^\n]+;$"),
            single(layouts, r"^        for \(index, callable\) in interface\.callables\..*?^        \}$"),
            single(layouts, r"^    pub\(super\) fn callable\(.*?^    \}$"),
            single(frames, r"^impl CallFrameShape \{.*?^\}$"),
            *functions(owner, "descriptor prepare_root enter_prepared_root prepare_child enter_prepared_child "
                       "push_prepared clear", methods=True),
            single(owner, r"^        let stack = InitializedRegion::new\(.*?^    \}$"),
            *functions(single(frames, r"^impl FrameStack \{.*?^\}$"), "insert_reserved pop clear", methods=True),
            *functions(machine, "ensure_owned_heap_range", methods=True),
            *functions(memory, "heap_allocated_len stack_top", methods=True),
        ]),
        # Both frame authority and ordinary memory permissions apply to
        # guest LOAD64/STORE64 and the host byte-copy paths.
        "ivm_access": "\n".join([
            single(permissions, r"^impl Perm \{.*?^\}$"),
            single(permissions, r"^impl BitOr for Perm \{.*?^\}$"),
            *(single(memory, rf"^    pub const {name}: [^\n]+$")
              for name in ("STACK_START", "STACK_SLOP", "INPUT_START", "INPUT_SIZE", "OUTPUT_START", "OUTPUT_SIZE")),
            *functions(owner, "check_access check_frame_access record_write record_frame_write", methods=True),
            *functions(memory, "region_perm check_perm load_guest_word store_u64 load_u64 "
                       "checked_region_bounds_for load_bytes store_bytes", methods=True),
            single(memory, r"^        Ok\(PreparedWrite \{.*?^        \}\)$"),
            single(memory, r"^    fn record_write\(&mut self, tracking: PreparedWrite\).*?\.record_write\(.*?\);$"),
            *(single(ordinary, rf"^                    instruction::wide::memory::{op} => \{{.*?^                    \}}$")
              for op in ("LOAD64", "STORE64")),
        ]),
        # Program installation resets the byte range and its append cursor
        # before the initial stack pointer is installed.
        "ivm_output_reset": "\n".join([
            single(install, r"^        self\.memory\.clear_program_heap\(\)\?;.*?"
                            r"^        self\.registers\.set\(31, self\.memory\.stack_top\(\)\);$"),
            *functions(memory, "clear_output", methods=True),
        ]),
        # Trusted active reads validate individual initialized result slots.
        # The existing ivm_returns pin covers finish and the child-to-parent
        # handoff. Public reads instead use the completed root descriptor.
        "ivm_results": "\n".join([
            *functions(owner, "entry_pc word_address active_result_word completed_result_word", methods=True),
            *functions(memory, "active_call_result", methods=True),
            single((vm / "call_runtime/values.rs").read_text(),
                   r"^                    let word = if is_returned \{.*?(?=\n                    match role \{)"),
            *functions(machine, "memory_privacy_range memory_load_privacy_tag ensure_public_memory", methods=True),
            *functions(calls, "public_call_result_word", methods=True),
        ]),
        # The generated windows start at r10 and end at r12 (mint/burn),
        # r14 (register/transfer) or r15 (nested call). The implicit r10
        # output overlaps the inputs. Even registration immediates and a
        # null transfer scope participate in the public input probes.
        "ivm_nested_public": "\n".join([
            *(single(syscalls, rf'^number = "0x{number:02X}"\nargs = [^\n]+\nret = [^\n]+$')
              for number in BITS),
            single(signatures, r"^    if let Err\(err\) = generate_syscall_signatures\(\) \{.*?^    \}$"),
            *functions(signatures, "generate_syscall_signatures register_window_len declared_registers"),
            single(machine, r'^include!\(concat!\(env!\("OUT_DIR"\), "/syscall_signatures\.rs"\)\);$'),
            *(single(machine, rf"^const SYSCALL_ARGS_{count}: [^\n]+;$") for count in (1, 3, 5, 6)),
            *functions(machine, "validate_syscall_privacy syscall_argument_references_private_memory "
                       "sanitize_syscall_output_privacy finalize_syscall_output_privacy "
                       "is_validated_literal_pointer", methods=True),
            single(literals, r"^    pub\(super\) fn pointer_starts\(.*?^    \}$"),
            *functions(memory, "inspect_region", methods=True),
            *(single(ranges, rf"^    (?:pub\(super\) )?fn {name}\(.*?^    \}}$") for name in
              ("is_empty", "lower_bound", "try_prepare_update", "apply_prepared_update", "insert_prepared",
               "remove_prepared", "intersection_len", "intersects")),
        ]),
        # ivm_entry checks the metadata ZK bit. Trace collection is a
        # separate option. Before executing a non-ZK image, stale private
        # state causes a local refusal. Include the tag handoff on reuse.
        "ivm_nested_mode": "\n".join([
            *functions(prepared, "metadata profile_id", methods=True),
            single(install, r"^        self\.program_image_valid = false;.*?^        self\.profile = image\.profile;$"),
            single(run, r"^        if !self\.zk_mode && \(self\.registers\.has_private\(\).*?^        \}$"),
            *functions(machine, "set_zk_trace_enabled activate_cached_runtime restore_syscall_output_privacy",
                       methods=True),
            *functions(registers, "has_private scrub_private try_clone_for_runtime_template", methods=True),
            single((vm / "ivm/private_cleanup.rs").read_text(), r"^impl IVM \{.*?^\}$"),
            *functions((vm / "memory/private_scrub.rs").read_text(), "scrub_private_ranges", methods=True),
            *(single(ranges, rf"^    pub\(super\) fn {name}\(.*?^    \}}$") for name in
              ("clear", "next_after", "try_clone_for_runtime_template", "try_prepare_restore", "restore_prepared")),
            *(single(template, rf"^    pub\(super\) fn {name}\(.*?^    \}}$") for name in ("new", "data")),
            single(machine, r"^        let registers = self\.registers\.try_clone_for_runtime_template\(\)\?;.*?"
                            r"^                zk_trace_enabled: self\.zk_trace_enabled,$"),
            single(machine, r"^        let template = template\.data\(\);.*?^        self\.private_memory_bytes\.clear\(\);$"),
            single(machine, r"^        self\.reset_execution_state\(\)\n.*?^            \.restore_prepared\(.*?;$"),
            *(m.group() for m in re.finditer(
                r"^        if vm\.reset_from_runtime_template\(&baseline\)\.is_err\(\) \{.*?^        \}$",
                cache, re.M | re.S)),
        ]),
        # Scrubbing preflights the complete diagnostic stream. Attached
        # tracking logs, trace storage and the external recorder are distinct.
        "ivm_scrub": "\n".join([
            single((abi / "instruction.rs").read_text(), r"^    pub const REGISTER_COUNT: [^\n]+;$"),
            single((vm / "parallel.rs").read_text(), r"^pub const REGISTER_COUNT: [^\n]+;$"),
            single(memory, r"^    pub const HEAP_MAX_SIZE: [^\n]+;$"),
            *functions(memory, "clear_tracking clear_program_heap", methods=True),
            *functions((vm / "execution_memory_recorder/private_scrub.rs").read_text(),
                       "record_private_scrub", methods=True),
            single((vm / "ivm/register_logging.rs").read_text(),
                   r"^    pub\(super\) fn clear_zk_trace_logs\(.*?^    \}$"),
            install,
        ]),
        # The public input and output windows, range search, syscalls and
        # register bank are pinned by ivm_nested_public and ivm_registers.
        # ivm_results, ivm_spills, ivm_access, ivm_alu, ivm_literals and
        # ivm_control pin the load, store, arithmetic and branch arms.
        # check_private_records covers canonical encoding and decoding.
        # Keep admission of opaque encoded buffers separate from selection.
        "ivm_private_transport": "\n".join([
            single(private_input, r"^pub const MAX_PRIVATE_INPUT_RECORD_BYTES_V1: [^\n]+;$"),
            single(private_input, r"^pub const MAX_PRIVATE_INPUTS_V1: [^\n]+;$"),
            single(private_input, r"^pub const MAX_PRIVATE_INPUT_TRANSPORT_BYTES_V1: usize =\n    [^\n]+;$"),
            *functions(host, "with_private_inputs with_encoded_private_inputs", methods=True),
        ]),
        "ivm_private_padding": "\n".join([
            single((vm / "gas.rs").read_text(), r"^pub fn cost_of\(instr: u32\).*?^\}$"),
            single(machine, r"^            if self\.zk_mode && self\.max_cycles != 0 && "
                            r"self\.cycles < self\.max_cycles \{.*?^            \}$"),
        ]),
        # Earlier branches can change the GET_PRIVATE_INPUT quote or dispatch
        # even while its own arms stay intact. Pin the complete match paths.
        # ivm_nested_public covers the private argument probe, ivm_nested_quote
        # the gas debit and ivm_nested_escrow reservation and error settlement.
        "ivm_private_quote": "\n".join([
            single(numbers, r"^pub const fn registered_syscall_access\(.*?^\}$"),
            single(numbers, r"^pub const fn is_json_getter_syscall\(.*?^\}$"),
            single(host, r"^pub const fn registered_host_syscall_gas_formula\(.*?^\}$"),
            *functions(default_host, "prepare_syscall syscall", methods=True),
            *functions((vm / "host/syscall_quote.rs").read_text(),
                       "common_syscall_gas_quote codec_gas_quote schema_gas_quote", methods=True),
            *functions(host, "common_syscall_gas_quote"),
            *functions((vm / "core_host.rs").read_text(), "codec_gas_quote schema_gas_quote", methods=True),
        ]),
        "ivm_tags": "\n".join([
            single(numbers, r"^pub const SYSCALL_GET_PRIVATE_INPUT: [^\n]+;$"),
            single(syscalls, r'^number = "0xFD"\nargs = [^\n]+\nret = [^\n]+\ngas = [^\n]+$'),
            single(machine, r"^const SYSCALL_ARGS_2: [^\n]+;$"),
            single((vm / "gas.rs").read_text(), r"^pub const HOST_PRIVATE_INPUT_GAS: [^\n]+;$"),
            single(host, r"^const GET_PRIVATE_INPUT_GAS: [^\n]+;$"),
            single(host, r"^            crate::syscalls::SYSCALL_GET_PRIVATE_INPUT => [^\n]+,$"),
            single(host, r"^            crate::syscalls::SYSCALL_GET_PRIVATE_INPUT => \{.*?^            \}$"),
            *functions(context, "install_selected_private_input", methods=True),
            *functions(machine, "alloc_host_private_tlv alloc_host_tlv zk_require_public_trap_operands "
                       "ensure_public_tlv_register store_u8 store_u32 store_u128 store_bytes "
                       "load_u32 load_u128 load_bytes", methods=True),
            *functions(memory, "store_u8 store_u32 store_u128 load_u32 load_u128", methods=True),
        ]),
        # inspect_region is subject to the same frame, initialized-byte,
        # region and physical image bounds as load_region. Check the slice
        # selectors used by those tests and the private interval backing.
        # Ordinary allocation, copy and zeroization primitives stay trusted.
        "ivm_nested_regions": "\n".join([
            *(single(source, rf"^impl {trait} for {owner_type} \{{.*?^\}}$")
              for source, owner_type in ((memory, "MemoryImage"), (frames, "FrameStack"),
                                         (frames, "BitmapStorage"), (storage, "Ranges"))
              for trait in ("Deref", "DerefMut")),
            *functions((vm / "ivm/engine.rs").read_text(), "set_heap_max_limit", methods=True),
            *functions(memory, "set_heap_max_limit", methods=True),
            single(machine, r"^            private_memory_bytes: memory_budget\.map_or_else\(.*?^            \),$"),
            single(ranges, r"^    pub\(super\) fn with_memory_budget\(.*?^    \}$"),
            *functions(ranges, "try_reserve_capacity", methods=True),
            *(single(storage, rf"^    pub\(super\) fn {name}\(.*?^    \}}$") for name in
              ("try_copy", "insert_reserved", "remove_at", "remove_range", "clear")),
        ]),
        # The V1 stack limit feeds both the prepared-runtime cache key and
        # the allocated VM. The entry and return pins cover x31 itself.
        "ivm_stack": "\n".join([
            single(resolved, r"^        let mut runtime = summary\n.*?^        runtime\.set_gas_limit\(.*?\);$"),
            *functions(single(cache, r"^impl ProgramSummary \{.*?^\}$"), "checkout_runtime", methods=True),
            *functions(single(cache, r"^impl RuntimeKey \{.*?^\}$"), "for_profile", methods=True),
            *functions(cache, "stack_limit_for_gas"),
            single(cache, r"^        let key = RuntimeKey::for_profile\(\n            contract\.profile_id\(\),.*?"
                          r"^        \);$"),
            single(cache, r"^        let mut vm = ivm::IVM::try_new_with_memory_budget\(gas_limit, "
                          r"&self\.execution_budget\).*?^        vm\.set_gas_limit\(.*?\);$"),
            single(policy, r"^impl IvmStackPolicy \{.*?^\}$"),
            *functions(config, "new adaptive", methods=True),
            single(config, r"^    pub const fn stack_limit_for_gas\(.*?^    \}$"),
            *functions(machine, "try_new_with_memory_budget try_new_from_config_with_memory_budget", methods=True),
            single(machine, r"^        let mem = match memory_budget \{.*?^        \};$"),
            *(single(memory, rf"^    pub const {name}: [^\n]+;$")
              for name in ("STACK_ALIGNMENT", "MIN_STACK_SIZE", "STACK_SIZE")),
            *functions(memory, "image_bytes_for_stack_limit", methods=True),
            *(single(constructor, clause)
              for constructor in functions(memory, "new_with_stack_limit new_with_stack_limit_funded", methods=True)
              for clause in (r"^        let total_size = [^\n]+;$", r"^        Self::new_with_image\(.*?^        \)$")),
            single(functions(memory, "new_with_image", methods=True)[0],
                   r"^        let mut mem = Memory \{.*?^            heap_alloc: [^\n]+,$"),
        ]),
        # ADDI moves x31 or copies a register, and ADD/SUB compute addresses.
        # The instruction fields and LD/SD arms are in opcodes and ivm_access.
        "ivm_spills": "\n".join([
            *(single(ordinary, rf"^                    instruction::wide::arithmetic::{op} => \{{.*?^                    \}}$")
              for op in ("ADDI", "ADD", "SUB")),
            *functions(machine, "zk_unary_tag zk_join_tags zk_apply_tag validate_memory_store_privacy "
                       "preflight_memory_store_privacy record_memory_store_privacy", methods=True),
            *functions(memory, "checked_output_append_cursor", methods=True),
        ]),
        # The remaining arithmetic operations in the compiled C10 corpus.
        # Keep unrelated arithmetic outside the value review.
        "ivm_alu": "\n".join(
            single(ordinary, rf"^                    instruction::wide::arithmetic::{op} => \{{.*?^                    \}}$")
            for op in ("SEQ", "SNE", "MUL", "XORI")),
        # c10_header already checks descriptor bounds, kinds and raw entry
        # extents. The VM dereferences the same ordered directory here.
        "ivm_literals": "\n".join([
            *functions(directory, "len get iter", methods=True),
            *functions(literals, "decode_literal_table collect"),
            *functions(literals, "entries", methods=True),
            single(literals, r"^    pub\(super\) fn for_budget\(.*?^    \}$"),
            *functions(prepared, "literal_table", methods=True),
            *functions(machine, "validate_indexed_literal_instructions"),
            *(single(ordinary, rf"^                    instruction::wide::memory::{op} => \{{.*?^                    \}}$")
              for op in ("LDLIT", "LDI64")),
        ]),
        # Keep the complete validation and planning loops together. A new
        # earlier match arm can change which pointer reaches a flat root.
        # The numeric frame review separately checks the JSON leaf encoders,
        # argument schema and hash. Generic Norito decoding remains trusted.
        "ivm_argument_plan": "\n".join([
            *functions((abi / "entrypoint.rs").read_text(), "value_subtree_end"),
            *functions((vm.parents[1] / "iroha_data_model/src/smart_contract/entrypoint/type_structure.rs")
                       .read_text(), "subtree_range_v1"),
            *functions(entrypoint, "entrypoint_value_subtree_range_v1 entrypoint_subtree_end "
                       "walk_entrypoint_value_atoms"),
            *functions(arguments, "canonical_norito_frame_len canonical_norito_frame decode_argument_frame "
                       "decode_record expected_pointer_type decode_canonical_norito validate_pointer_payload "
                       "validate_pointer_atom validate_argument_atoms validate_record_shape plan_argument_atoms "
                       "build_decode_plan prepare_argument_record_with_gas_limit"),
            *functions(arguments, "canonical_bytes schema_bytes is_bound_to precharge_vm gas", methods=True),
            *functions(arguments, "argument_record_gas_for_bytes"),
            *(single(arguments, rf"^const ARGUMENT_DECODE_GAS_{suffix}: [^\n]+;$")
              for suffix in ("BASE", "PER_BYTE")),
            single(machine, r"^    pub fn set_gas_limit\(&mut self, limit: u64\) \{.*?^    \}$"),
            *functions(machine, "prepay_argument_decode has_prepaid_argument_decode argument_decode_is_prepaid "
                       "consume_prepaid_argument_decode", methods=True),
        ]),
        # Materialize each copied TLV before ivm_tables writes the ordered
        # root slots. Reserve both tables even when a pointer spills to HEAP.
        "ivm_argument_storage": "\n".join([
            *functions(arguments, "allocation_lengths raw_heap_bytes", methods=True),
            *functions(arguments, "aligned_allocation_bytes"),
            single(arguments, r"^fn materialize_decode_plan\(.*?"
                              r"(?=^    let mut words = Vec::with_capacity\(plan\.roots\.len\(\)\);)"),
            *functions(context, "preflight_host_tlv_allocations_with_reserved_heap alloc_encoded_host_tlv",
                       methods=True),
            single(cursor, r"^    pub\(super\) fn recompute_input_bump_from_memory\(.*?^    \}$"),
            *functions(cursor, "read_input_cursor_range", methods=True),
            single(install, r"^        self\.recompute_input_bump_from_memory\(\)\?;$"),
            single(machine, r"^                input_bump_next: self\.input_bump_next,$"),
            single(machine, r"^        self\.input_bump_next = template\.input_bump_next;$"),
            *functions(machine, "preflight_host_tlv_allocations_from preflight_host_tlv_allocations_with_reserved_heap "
                       "preflight_fresh_host_tlv_allocations_with_reserved_heap alloc_input_tlv alloc_host_tlv "
                       "store_bytes", methods=True),
            *(single(memory, rf"^    pub const {name}: [^\n]+;$") for name in ("HEAP_MAX_SIZE", "HEAP_SIZE")),
            *functions(memory, "heap_limit preload_input", methods=True),
        ]),
        # Read the public envelope under the callable's expected role.
        # ivm_results pins public memory checks and c10_header pins the
        # byte-level TLV validator, including version, hash and exact size.
        "ivm_argument_read": "\n".join([
            *functions(calls, "validate_call_pointer_role", methods=True),
            *functions(machine, "ensure_owned_tlv_range inspect_owned_public_tlv_header validate_tlv", methods=True),
            *functions(memory, "checked_region_bounds load_region", methods=True),
            single(pointers, r"^const ABI_V1_POINTER_TYPES: .*?^\];$"),
            *functions(pointers, "is_type_allowed_for_policy current_policy"),
        ]),
        # Root slot order and register handoff. Reserving result space leaves
        # its bitmap fresh. Aggregate allocation semantics remain separate.
        "ivm_tables": "\n".join([
            *functions(arguments, "decoded_table_bytes result_table_bytes install_empty_call_arguments"),
            *functions(arguments, "word_count install_call_arguments", methods=True),
            single(arguments, r"^    let mut words = Vec::with_capacity\(plan\.roots\.len\(\)\);.*?^\}$"),
            single(arguments, r"^    prepared\.precharge_vm\(vm\)\?;.*?^\}$"),
            *functions(calls, "retain_captured_root_tables", methods=True),
            *functions(context, "write_register alloc_heap store_u64", methods=True),
            *functions(machine, "alloc_heap store_u64", methods=True),
            *functions(memory, "alloc", methods=True),
        ]),
    }


def callable_fragments(crates: Path, policy: str, norito: str) -> dict[str, str]:
    """CNTR callable tapes, their flattened table widths and declared roots.

    Review the CS1 codec and slot rules used by these images. Generic Norito
    derivation and the checks on the payload behind a pointer remain separate.
    """
    abi = crates / "ivm_abi/src"
    calls = (abi / "call.rs").read_text()
    schema = (abi / "call/schema.rs").read_text()
    codec = (abi / "call/schema/codec.rs").read_text()
    analysis = (abi / "call/schema/analysis.rs").read_text()
    public = (abi / "call/schema/conversion.rs").read_text()
    lists = (abi / "list.rs").read_text()
    model = crates / "iroha_data_model/src/smart_contract"
    entrypoint = (model / "entrypoint.rs").read_text()
    structure = (model / "entrypoint/type_structure.rs").read_text()
    runtime = (crates / "ivm/src/call_runtime.rs").read_text()
    values = (crates / "ivm/src/call_runtime/values.rs").read_text()
    return {
        # A minor-0 compact field encloses a CS1 tape with a fixed u64
        # node count. The node count is neither arity nor storage width.
        "ivm_cs1": "\n".join([
            single(calls, r"^#\[derive\([^\n]+\)\]\n#\[norito_schema\([^\n]+\)\]\n"
                          r"pub struct EmbeddedCallableV1 \{.*?^\}$"),
            single(schema, r"^pub enum CallTypeNodeV1 \{.*?^\}$"),
            single(codec, r"^const MAGIC: [^\n]+;$"),
            *functions(codec, "kind_tag decode_kind field decode"),
            single(codec, r"^impl SerializePayload for CallSchemaV1 \{.*?^\}$"),
            *(single(codec, rf"^impl<'de> {trait}<'de> for CallSchemaV1 \{{.*?^\}}$")
              for trait in ("DeserializePayload", "DecodeFromSlice")),
            single(norito, r"^const DENSE_LAYOUT_BIT: .*?^const DENSE_LAYOUT_CODE: [^\n]+;$"),
            single(norito, r"^pub const fn is_dense_layout_code\(.*?^\}$"),
            *functions(norito, "read_raw_seq_len_slice read_seq_len_slice dense_layout_active write_seq_len"),
            *functions(norito, "read_prefix", methods=True),
        ]),
        # Nonempty products sum their children. Unit is one word and
        # a list is one handle regardless of the element subtree width.
        "ivm_widths": "\n".join([
            *(single(calls, rf"^pub const MAX_CALL_SCHEMA_{name}_V1: [^\n]+;$") for name in ("NODES", "DEPTH")),
            single(calls, r"^impl EmbeddedCallableV1 \{.*?^\}$"),
            single(schema, r"^impl FlatTypeNodeV1 for CallTypeNodeV1 \{.*?^\}$"),
            *functions(schema, "child_count word_count", methods=True),
            *functions(structure, "child_count", methods=True),
            *functions(entrypoint, "is_canonical_kotodama_struct_name is_canonical_kotodama_identifier"),
            single(analysis, r"^impl CallSchemaSummaryV1 \{.*?^\}$"),
            *functions(analysis, "valid_node unique_fields"),
            *functions(analysis, "analysis_reservation_bytes analyze analyze_into scan", methods=True),
            *(single(lists, rf"^pub const LIST_{name}_V1: [^\n]+;$")
              for name in ("MIN_CAPACITY", "MAX_CAPACITY", "HEADER_WORDS", "WORD_BYTES")),
            *functions(lists, "try_new allocation_bytes", methods=True),
        ]),
        "ivm_callables": "\n".join([
            # The public return label is checked against the ordered type
            # tree. It is separate from the schema measured during capture.
            single(policy, r"^        match \(\n            entrypoint\.return_type\.as_deref\(\),.*?^        \}$"),
            single(entrypoint, r"^pub const MAX_ENTRYPOINT_RETURN_WORDS: [^\n]+;$"),
            single(entrypoint, r"^    pub const fn canonical_type_name\(self\).*?^    \}$"),
            *functions(entrypoint, "canonical_type_name", methods=True),
            *functions(entrypoint, "take_rendered_entrypoint_children"),
            single(policy, r"^    let mut callable_roots = entrypoint_pcs\.clone\(\);.*?"
                           r"^    validate_callable_tables\(.*?\?;$"),
            *functions(policy, "validate_callable_tables is_direct_call direct_control_flow_target"),
            *functions(public, "matches_entrypoint_type matches_entrypoint_arguments matches_public_nodes",
                       methods=True),
            *functions(public, "matches_public_nodes"),
            single(schema, r"^    pub const fn is_private\(.*?^    \}$"),
            *functions(schema, "contains_private pointer_type", methods=True),
            *functions(runtime, "validate_call_word", methods=True),
            single((crates / "ivm/src/call_runtime/layouts.rs").read_text(),
                   r"^    pub\(super\) fn node\(.*?^    \}$"),
            # Preserve the returned flag across tuple descent. ivm_results
            # covers the intervening active-word read and privacy check.
            single(values, r"^    pub\(super\) fn validate_call_values\(.*?"
                           r"(?=^                    let word = if is_returned \{)"),
            single(values, r"^                    match role \{.*?^    \}$"),
            *functions(values, "ensure_call_heap_footprint", methods=True),
        ]),
    }


def signed_attachment_fragments(crates: Path, tx: str, norito: str) -> list[str]:
    """Follow the V1 signed envelope's second field to payload field 8.

    The browser emits a present, one-byte field containing Option::None.
    Pin the decoder's field order, exact consumption and absence tag. Other
    field types, admission and signature verification remain dependencies.
    """
    model = (crates / "iroha_data_model/src/transaction/signed.rs").read_text()
    version = (crates / "iroha_version/src/lib.rs").read_text()
    codec = (crates / "norito/src/lib.rs").read_text()
    option = (crates / "norito/src/core/prepared_option.rs").read_text()
    return [
        *functions(tx, "decode_versioned from_verified_payload signed", methods=True),
        single(model, r"^impl iroha_version::Version for SignedTransaction \{.*?^\}$"),
        single(model, r"^impl iroha_version::codec::DecodeVersioned for SignedTransaction \{.*?^\}$"),
        *functions(version, "decode_exact_versioned decode_exact_versioned_with_raw", methods=True),
        *functions(codec, "decode_exact_from_slice decode_exact_from_slice_under_active_limits", methods=True),
        *functions(norito, "decode_field_canonical_from_slice decode_field_canonical_slice "
                   "decode_field_with_slice_decoder"),
        *functions(model, "read_aos_field decode_slice_field"),
        # ivm_cs1 covers the shared read_prefix method.
        single(norito, r"^pub const fn default_encode_flags\(.*?^\}$"),
        *functions(norito, "read_len_from_slice_with_flags read_raw_len_from_slice_with_flags "
                   "compact_len_enabled_for_flags decode_varint_from_slice decode_varint"),
        *(single(model, rf"^    pub struct {name} \{{.*?^    \}}$")
          for name in ("SignedTransaction", "TransactionPayload")),
        *(single(model, rf"^impl<'a> norito::core::DecodeFromSlice<'a> for model::{name} \{{.*?^\}}$")
          for name in ("SignedTransaction", "TransactionPayload")),
        single(norito, r"^impl<'a, T> DecodeFromSlice<'a> for Option<T>.*?^\}$"),
        *functions(norito, "decode_option"),
        single(option, r"^pub\(super\) fn option_payload_prefix\(.*?^\}$"),
        *functions(model, "attachments", methods=True),
        # Both TransactionPayload and SignedTransaction expose this getter.
        *re.findall(r"^    pub fn instructions\(&self\) -> &Executable \{.*?^    \}$",
                    model, flags=re.MULTILINE | re.DOTALL),
    ]


def application_fragments(base: Path, host: str) -> dict[str, str]:
    """Ordinary retained effects on the deployed contract and Initial executor path.

    Pin the handoffs and failure decisions, including revalidation around each
    effect. Native handler semantics, runtime selection, fees, complementary
    callbacks and the storage engine remain separate obligations.
    """
    executor = (base / "executor.rs").read_text()
    policy = (base / "executor_initial_permission_authority.rs").read_text()
    code = (base / "smartcontracts/code.rs").read_text()
    isi = (base / "smartcontracts/isi/mod.rs").read_text()
    nested = (base / "smartcontracts/ivm/host/contract_calls.rs").read_text()
    attachments = (base / "smartcontracts/ivm/host/attachment_lifecycle.rs").read_text()
    custody = (base / "executor/attachment_custody/host.rs").read_text()
    syscalls = (base.parents[1] / "ivm_abi/src/syscalls.rs").read_text()
    state = (base / "state.rs").read_text()
    roles = (base / "state/range_bounds.rs").read_text()
    errors = (base / "execution_attempt.rs").read_text()
    scope = (base / "executor/root_scope.rs").read_text()
    routing = (base / "sumeragi/lanes/routing.rs").read_text()
    manifests = (base / "smartcontracts/code/registered_manifest.rs").read_text()
    assets = (base / "smartcontracts/isi/asset.rs").read_text()
    profile = (base / "smartcontracts/ivm/profile.rs").read_text()
    world = (base / "smartcontracts/isi/world.rs").read_text()
    model = base.parents[1] / "iroha_data_model/src"
    contracts = (model / "smart_contract.rs").read_text()
    bech32 = (model / "bech32.rs").read_text()
    commitment = (model / "account/commitment.rs").read_text()
    signing = (model / "ivm_c10/manifest/signing.rs").read_text()
    metadata = (base.parents[1] / "ivm_abi/src/metadata.rs").read_text()
    norito = (base.parents[1] / "norito/src/core.rs").read_text()
    ivm = base.parents[1] / "ivm/src"
    admission = base.parents[1] / "ivm_artifact_admission/src"
    artifact = (admission / "lib.rs").read_text()
    declarations = (admission / "policy.rs").read_text()
    query = single(host, r"^impl QueryStateRefOps for QueryStateRef<.*?^\}$")
    snapshot = single(executor, r"^impl ContractEntrypointAuthorizationSnapshot \{.*?^\}$")
    resolved, initial, body = functions(
        executor, "execute_resolved_contract_invocation execute_initial_instruction execute_transaction_body",
        methods=True,
    )
    burn, = functions(policy, "validate_initial_native_instruction_authority")
    tx = (base / "tx.rs").read_text()
    signed, = functions(tx, "execute_signed_transaction_in_overlay", methods=True)
    attempt = single((base / "state/output_network.rs").read_text(),
                     r"^pub\(super\) fn execute_network_attempt_with_amx<.*?^\}$")
    owner = (base / "state/output_producer.rs").read_text()
    staged = (base / "state/transaction_config.rs").read_text()
    prepare, apply = functions(state, "prepare_apply apply_prepared", methods=True)
    return {
        **execution_fragments(ivm, resolved),
        **callable_fragments(base.parents[1], declarations, norito),
        # Deployed ContractCall uses the signed record. Its optional review
        # metadata must agree when present. asset_context pins the selected
        # descriptor and handoff to CoreHost, ivm_returns the route into
        # install_call_arguments. The overlay can reuse a bound preparation.
        "ivm_argument_host": "\n".join([
            single(policy, r"^            ensure_contract_invocation_metadata_binding\(.*?^            \)\?;$"),
            *functions(executor, "ensure_contract_invocation_metadata_binding encode_contract_argument_record "
                       "prepare_validated_contract_argument_record"),
            *functions((ivm.parents[1] / "ivm_abi/src/arguments.rs").read_text(), "encode_argument_record_from_json"),
            *functions((base / "pipeline/overlay.rs").read_text(),
                       "parse_prepared_contract_invocation_execution_context apply_contract_call_execution_context"),
            single(resolved, r"^        let precharge_result = contract_call_context\n.*?"
                             r"(?=^        let contract_runtime_context = )"),
            *functions(host, "with_accounts_and_argument_record prepared_entrypoint_arguments", methods=True),
        ]),
        # Root and child frames bind an entrypoint grant separately from
        # the contract subject that executes the queued instructions.
        "asset_context": "\n".join([
            *functions(executor, "parse_prepared_contract_invocation_execution_context"),
            *functions(executor, "runtime_context", methods=True),
            *functions(host, "set_contract_runtime_context set_contract_entrypoint_authorization", methods=True),
            single(resolved, r"^        let entrypoint_authorization = authorize_prepared_contract_selector\(.*?"
                             r"(?=^        let heap_limit = )"),
            single(resolved, r"^        let contract_runtime_context = .*?"
                             r"^            contract_call_context\.argument_record,\n        \);$"),
            single(resolved, r"^        host\.set_contract_runtime_context.*?\n"
                             r"        host\.set_contract_entrypoint_authorization[^\n]+;$"),
            single(nested, r"^        let caller = self\n            \.current_contract_runtime_context.*?"
                           r"^        if caller\.contract_subject != .*?^        \}$"),
            single(nested, r"^        let permission =\n            crate::executor::nested_contract_entrypoint_authorization"
                           r".*?^            state\.smart_contract_heap_limit\(\)\n        \};$"),
            single(nested, r"^        let snapshot = self\.snapshot_nested_contract_call\(\);.*?^    \}$"),
        ]),
        "asset_grants": "\n".join([
            single(executor, r"^pub\(crate\) struct ContractEntrypointAuthorizationSnapshot \{.*?^\}$"),
            *functions(snapshot, "new with_parent descends_from is_root validate_chain_structure "
                       "validate validate_live validate_for_authority", methods=True),
            *functions(executor, "resolve_prepared_contract_entrypoint callable_contract_entrypoint_authorization "
                       "nested_contract_entrypoint_authorization authority_has_borrowed_permission"),
            *functions(policy, "authorize_prepared_contract_selector current_contract_authorization_manifest "
                       "enforce_named_contract_entrypoint_authorization"),
            *functions(code, "bound_contract_subject_from_world borrow_bound_contract_subject_from_world "
                       "try_borrow_bound_contract_subject_from_world"),
        ]),
        # The borrowed grant search above visits the account first and then
        # its assigned roles. Only a completed malformed payload is skipped.
        "asset_tokens": "\n".join([
            *functions(executor, "read_permission_payload"),
            *functions(errors, "json_decode_attempt_error classify_json_decode_attempt_error "
                       "norito_decode_attempt_error crypto_public_key_decode_deferred"),
            *functions(state, "account account_permissions_iter account_inherent_permissions "
                       "account_roles_iter", methods=True),
            *functions((model / "role.rs").read_text(), "permissions", methods=True),
            single(roles, r"^pub struct RoleIdByAccount<.*?^\}$"),
            single(roles, r"^    pub fn new\(account_id: &'role AccountId\).*?^    \}$"),
            single(roles, r"^impl<'role> RangeBounds<dyn AsRoleIdByAccount .*?^\}$"),
            single(roles, r"^impl AsRoleIdByAccount for RoleIdWithOwner \{.*?^\}$"),
        ]),
        # The public request, native transaction domain and deployment
        # must all use the network identity of the observed Core state.
        "asset_network": "\n".join([
            *functions((base.parents[1] / "iroha_torii/src/app_auth.rs").read_text(),
                       "verify_canonical_network_request verify_canonical_network_request_with_replay_admission "
                       "verify_canonical_request_for_network canonical_request_auth_headers_present "
                       "validate_canonical_request_singleton_headers verify_present_canonical_credentials"),
            *functions(tx, "validate_common", methods=True),
            single(world, r"^    impl Execute for scode::CommitContractDeployment \{.*?^    \}$"),
            # The deployment refuses an address that the protected policy covers.
            *functions(code, "protected_contract_namespaces_cover"),
        ]),
        # A hook stages a physical deletion before execution. Error
        # results clear the overlay (asset_queue) and both live checks
        # precede marker removal (asset_apply).
        "asset_completion": "\n".join([
            single(resolved, r"^        host\.set_query_state_with_vrf_epoch_seeds\(.*?"
                             r"(?=^        host\.set_chain_id\()"),
            *functions(host, "set_contract_lifecycle_transition stage_durable_state_update", methods=True),
        ]),
        # Deployment emits Bech32m. The parser checks either checksum and
        # keeps the exact accepted literal, including for subject derivation.
        # Pin the framing and admission decisions, assuming the primitives.
        "asset_address": "\n".join([
            single(contracts, r"^pub const CONTRACT_ADDRESS_HRP: .*?"
                              r"^pub const CONTRACT_ADDRESS_LITERAL_LEN_V1: .*?;$"),
            *functions(contracts, "derive as_str", methods=True),
            single(contracts, r"^impl AsRef<str> for ContractAddress \{.*?^\}$"),
            single(contracts, r"^impl<'a> norito::core::DeserializePayload<'a> for ContractAddress \{.*?^\}$"),
            single(contracts, r"^impl FromStr for ContractAddress \{.*?^\}$"),
            single(contracts, r"^impl norito::json::JsonDeserialize for ContractAddress \{.*?^\}$"),
            *functions(contracts, "reserve_contract_json_decode decode_contract_address"),
            single(bech32, r"^impl Variant \{.*?^const CHARSET_VALUES: .*?^\};$"),
            single(bech32, r"^impl<'a> Hrp<'a> \{.*?^\}$"),
            single(bech32, r"^impl<'a> Decoded<'a> \{.*?^\}$"),
            single(bech32, r"^impl Iterator for DataBytes<'_> \{.*?^\}$"),
            *functions(bech32, "char_value decode_borrowed decode"),
            single((model / "account/protocol_domains.rs").read_text(),
                   r"^pub const CONTRACT_SUBJECT: ProtocolDomain = ProtocolDomain::new\(.*?^\);$"),
            *functions((model / "account.rs").read_text(), "protocol", methods=True),
            *functions(commitment, "protocol assemble", methods=True),
            *functions(commitment, "write_protocol write_frame"),
        ]),
        # Reconstruct the subject, active and retained identities and the
        # reverse alias at dispatch. Snapshot.validate_live checks both
        # directions again around each effect (asset_grants, asset_apply).
        "asset_identity": "\n".join([
            *functions(code, "fetch_contract_lifecycle_binding fetch_instance_binding "
                       "fetch_bound_contract_subject fetch_bound_contract_identity"),
            *functions(code, "validate_for", methods=True),
            *functions(contracts, "dataspace_id subject_id is_held_at validate", methods=True),
            single(contracts, r"^pub const MAX_CONTRACT_EMERGENCY_HOLD_BLOCKS_V1: .*?"
                              r"^pub const CONTRACT_LIFECYCLE_CONTROL_VERSION_V1: [^\n]+;$"),
            single(state, r'^#\[norito_schema\(name = "iroha_core::state::ContractAliasBindingRecord"\)\]'
                          r'.*?^pub struct ContractAliasBindingRecord \{.*?^\}$'),
            single((model / "smart_contract/artifact_id.rs").read_text(),
                   r"^impl ContractArtifactId \{.*?^\}$"),
            *functions(scope, "ensure_contract_scope ensure_committed_contract_scope "
                       "ensure_address_scope ensure_committed_artifact_scope "
                       "ensure_committed_artifact_scope_with"),
            *functions(routing, "read_routing_root_scope read_committed_root_scope"),
            single((model / "parameter/system.rs").read_text(),
                   r"^    static HANDSHAKE_META_ID: .*?^    pub fn handshake_meta_id_ref\(\).*?^    \}$"),
        ]),
        # Private roots compare the signed scope to the transaction, World
        # and addressed artifact. A missing scope never defaults to Global.
        "asset_root_scope": "\n".join([
            *functions(scope, "execution_root_scope ensure_committed_address_artifact_scope "
                       "captured_dataspace captured_artifact_id"),
            # The first ingress read can reuse a completed quote only at
            # an unmetered root. The payload comparison still governs reuse.
            single(routing, r"^struct CompletedRootScopeRead \{.*?^impl IngressFeeReads \{.*?^\}$"),
            single(routing, r"^pub\(crate\) enum RootScopeReadScope \{.*?^\}$"),
            *functions(routing, "with_reused_root_scope_reads with_root_scope_reads reuse_or_decode_root_scope"),
            *functions(norito, "unmetered_encode_root"),
        ]),
        # The live grant check alone has no height. Check the explicit
        # height-aware overlay paths and the separate lifecycle marker
        # used at entry and rechecked at completion.
        "asset_lifecycle": "\n".join([
            single(code, r"^pub\(crate\) const CONTRACT_LIFECYCLE_STATE_PREFIX: .*?"
                         r"^impl PendingContractLifecycle \{.*?^\}$"),
            *functions(state, "next_lifecycle_transition_seed", methods=True),
            *functions(code, "new_pending_contract_lifecycle contract_lifecycle_state_key "
                       "pending_contract_lifecycle set_pending_contract_lifecycle "
                       "validate_contract_lifecycle_completion validate_contract_lifecycle_state_completion"),
            *functions(snapshot, "validate_at_height validate_execution_allowed "
                       "validate_for_authority_at_height", methods=True),
            *functions((base / "pipeline/overlay.rs").read_text(), "validate_authorization_snapshot "
                       "validate_authorization_snapshot_for_authority", methods=True),
            *functions(executor, "ensure_lifecycle_hook_cannot_mutate_contract_binding"),
        ]),
        # RegisteredManifest::get compares the stored definition against
        # the compiled C10 ABI V1 profile. Keep the definition's ABI and
        # metering inputs tied to that family.
        "asset_profile": "\n".join([
            single((base.parents[1] / "ivm_abi/src/profile.rs").read_text(),
                   r"^impl IvmProfileId \{.*?^\}$"),
            single(profile, r"^const ABI_VERSION: [^\n]+;$"),
            single(profile, r"^impl ResolvedIvmProfile \{.*?^\}$"),
            *functions(profile, "activates is_selected resolve_selected resolve_abi_hash"),
        ]),
        # Invocation requires a current instance. Permission selection uses
        # the retained, dataspace-qualified signed catalog of that binding.
        "asset_manifest": "\n".join([
            *functions(policy, "retained_contract_authorization_manifest"),
            *functions(manifests, "get captured_c10 permissions authorization hashes agrees_with", methods=True),
            *functions((base / "smartcontracts/ivm.rs").read_text(), "validate_manifest_hash_fields"),
            *(single(contracts, rf"^    pub enum {name} \{{.*?^    \}}$") for name in
              ("EntryPointKind", "EntrypointAuthorizationV1", "ContractPermissionScopeV1")),
            single(contracts, r"^    pub struct ContractPermissionDescriptorV1 \{.*?^    \}$"),
            *functions(contracts, "validate_contract_permission_table", methods=True),
            single(contracts, r"^    impl EntrypointAuthorizationV1 \{.*?^    \}$"),
        ]),
        # The admitted descriptor and the projection stored in the catalog
        # must carry the same kind, authorization and permission declarations.
        "asset_declarations": "\n".join([
            *functions(artifact, "verify_contract_artifact_with_memory_budget_for_profile "
                       "verify_contract_artifact_owned verified_from_parts"),
            *functions(metadata, "to_manifest_descriptor", methods=True),
            single(declarations, r"^    if !validate_contract_permission_table\(.*?^    \}$"),
            single(declarations, r"^        if !entrypoint\n            \.authorization.*?"
                                 r"^        match \(entrypoint\.kind, canonical_lifecycle_kind\) \{.*?^        \}$"),
        ]),
        # The publication vector exporter enters the same production admission
        # through the offline ABI V1 entrypoint. The C10 descriptor carries
        # the projected fields in wire order, without the executable PC.
        "asset_projection": "\n".join([
            *functions(artifact, "verify_contract_artifact parse_contract_metadata_for_profile "
                       "validate_contract_envelope"),
            *functions(metadata, "parse_for_profile parse_header_for_profile", methods=True),
            *functions((base.parents[1] / "ivm_abi/src/metadata/program_header.rs").read_text(),
                       "parse_sections", methods=True),
            single((model / "ivm_c10/manifest.rs").read_text(),
                   r"^#\[derive\([^\]]+\)\]\n(?:#\[[^\n]+\]\n)*"
                   r"pub struct EntrypointDescriptorC10V1 \{.*?^\}$"),
            single(signing, r"^impl TryFrom<TriggerDescriptor> for TriggerDescriptorC10V1 \{.*?^\}$"),
        ]),
        # Custom CNTR type trees use fixed byte-vector lengths, compact
        # map fields and ordered, individually boxed tuple/record children.
        "asset_state_types": "\n".join([
            single(metadata, r"^#\[derive\([^\n]+\)\]\n#\[norito_schema\([^\n]+\)\]\n"
                             r"pub struct EmbeddedStateDescriptor \{.*?^\}$"),
            single(metadata, r"^const EMBEDDED_STATE_TYPE_TAG_INT: .*?"
                             r"^pub const MAX_EMBEDDED_STATE_TYPE_DEPTH_V1: [^\n]+;$"),
            *functions(metadata, "validate_embedded_state_type_iterative expect_payload_consumed "
                       "encode_embedded_state_owned_child decode_embedded_state_owned_child "
                       "decode_embedded_state_byte_vec decode_embedded_state_byte_vec_sequence "
                       "encode_embedded_state_type_payload decode_embedded_state_type_payload"),
            single(metadata, r"^impl SerializePayload for EmbeddedStateType \{.*?^\}$"),
            *(single(metadata, rf"^impl<'a> {codec}<'a> for EmbeddedStateType \{{.*?^\}}$")
              for codec in ("DeserializePayload", "DecodeFromSlice")),
        ]),
        # Admission checks identifiers and supported nested declarations.
        # The signed state table stores the ordered name and formatted type.
        "asset_state_names": "\n".join([
            single(declarations, r"^    validate_kotoba_entries\(.*?"
                                 r"^    validate_dynamic_access_hint_state_maps\($"),
            *functions(declarations, "validate_state_descriptors validate_runtime_state_schema "
                       "is_canonical_source_identifier is_canonical_source_declaration_name "
                       "is_supported_state_map_key validate_state_type validate_pending_state_type "
                       "validate_pending_struct_fields schedule_nested_state_types"),
            *functions(artifact, "manifest_state_descriptors manifest_state_type_name "
                       "manifest_scalar_state_type_name schedule_manifest_state_type_name"),
            single(contracts, r"^    #\[derive\([^\]]+\)\]\n(?:    #\[[^\n]+\]\n)*"
                              r"    pub struct StateDescriptor \{.*?^    \}$"),
        ]),
        # The signing payload has its own nominal schema and borrows the
        # original field codecs. Numeric and argument reviews separately pin
        # shared schema, CRC, header and compact length implementations.
        "asset_signing_frame": "\n".join([
            single(signing, r"^#\[derive\([^\n]+\)\]\n#\[norito_schema\([^\n]+\)\]\n"
                            r"pub struct ManifestSignaturePayloadC10V1<.*?^\}$"),
            single((model / "smart_contract/manifest_projection.rs").read_text(),
                   r"^impl<T: SerializePayload> SerializePayload for BorrowedManifestValue<.*?^\}$"),
            *functions(norito, "encoded_payload_len encoded_payload_len_recording encoded_frame_len "
                       "to_bytes_bounded unowned_frame_bytes to_bytes_bounded_with_admission"),
            single(norito, r"^impl<'a> FixedCapacityVecWriter<'a> \{.*?^\}$"),
            single(norito, r"^impl Write for FixedCapacityVecWriter<'_> \{.*?^\}$"),
        ]),
        # Check the C10 signed projection, registration and restore gates.
        # Signature verification itself remains an external implementation.
        "asset_registration": "\n".join([
            *functions(signing, "signature_payload signature_payload_bytes same_signed_content", methods=True),
            *(single(signing, rf"^impl TryFrom<{name}> for {name}C10V1 \{{.*?^\}}$")
              for name in ("ContractManifest", "EntrypointDescriptor")),
            *functions(world, "ensure_c10_manifest_signature verify_manifest_provenance "
                       "ensure_manifest_signer_authority verify_registered_contract_artifact_for_manifest",
                       methods=True),
            single(world, r"^    impl Execute for iroha_data_model::ivm_c10::RegisterSmartContractCodeC10V1 "
                          r"\{.*?^    \}$"),
            *functions(manifests, "verify_provenance"),
            single(manifests, r"^    for \(id, manifest\) in world\.c10_contract_manifests\(\)\.iter\(\) "
                              r"\{.*?^    \}$"),
        ]),
        # Pin which wrapper the manifest uses, its parse-error propagation
        # and the public arguments passed to the external verifier.
        "asset_publisher": "\n".join([
            single(manifests, r"^use [^;\n]+::verify_signature_for_signer;$"),
            *functions((base / "smartcontracts/isi/helpers.rs").read_text(), "verify_signature_for_signer"),
        ]),
        # Match the caller's named descriptor to the same entry PC selected
        # for execution. Nested dispatch indexes the original table by ordinal.
        "asset_selectors": "\n".join([
            single((ivm / "prepared/entrypoints.rs").read_text(),
                   r"^    pub\(super\) fn prepare\(.*?^    pub\(super\) fn get\(.*?^    \}$"),
            *functions((ivm / "prepared.rs").read_text(),
                       "entrypoint_pc entrypoint_descriptor entrypoint_requires_private_inputs", methods=True),
            *functions(executor, "ensure_contract_invocation_code_hash reject_unavailable_private_input_entrypoint "
                       "validate_prepared_contract_lifecycle_call"),
            *functions(executor, "resolve_contract_invocation", methods=True),
            single(resolved, r"^        let manifest = crate::smartcontracts::code::registered_manifest::"
                             r"RegisteredManifest::get\(.*?(?=^        let entrypoint_authorization = )"),
            *functions(code, "validate_contract_lifecycle_call ensure_contract_entrypoint_lifecycle "
                       "ensure_contract_execution_allowed"),
        ]),
        "asset_nested": "\n".join([
            *functions(host, "resolve_bound_contract_dispatch_identity_by_address "
                       "bound_contract_dispatch_identity prepare_nested_contract contract_address_is_active",
                       methods=True),
            *functions(query, "bound_contract_dispatch_identity_by_address "
                       "enforce_named_contract_entrypoint_authorization ensure_contract_entrypoint_lifecycle",
                       methods=True),
            single(nested, r"^        let address_bytes =\n            Self::decode_pointer_tlv\(.*?"
                           r"(?=^        // Cache warmth )"),
            single(nested, r"^        let prepared = self\n            \.prepare_nested_contract\(.*?"
                           r"(?=^        let permission =\n)"),
            single(nested, r"^        let entrypoint_pc = prepared.*?^        child\.set_gas_limit\(child_limit\);$"),
        ]),
        # asset_context and asset_nested check the caller, binding and grant.
        # Pin the rest of the handoff through successful installation, including
        # the reserved child budget and the descriptor's zero-argument route.
        "asset_nested_input": "\n".join([
            # Earlier delegated handlers must not intercept 0xA9. Return
            # the exact prepared allowance to the VM's reserved path.
            *functions(host, "is_codec_forwarded_syscall is_default_forwarded_syscall", methods=True),
            single(host, r"^            ivm::syscalls::SYSCALL_CALL_CONTRACT => \{.*?^            \}$"),
            single(host, r"^        if let Some\(quote\) = response_quote \{.*?^        \}$"),
            single(host, r"^                ivm::syscalls::SYSCALL_CALL_CONTRACT => [^\n]+$"),
            *functions(host, "nested_contract_host_gas", methods=True),
            single((ivm / "limits.rs").read_text(), r"^pub const MAX_NESTED_CONTRACT_CALL_DEPTH: [^\n]+;$"),
            single(nested, r"^    pub\(super\) fn quote_contract_call_descriptors\(.*?^    \}$"),
            single(nested, r"^    pub\(super\) fn handle_call_contract\(.*?(?=^        let caller = self)"),
            single(nested, r"^        let request_bytes = Self::quote_contract_call_descriptors\(.*?"
                           r"(?=^        let address_bytes =\n)"),
            single(nested, r"^        boundary_gas = Self::nested_contract_host_gas\(.*?"
                           r"(?=^        let prepared = self)"),
            single(nested, r"^        let return_schema = descriptor.*?(?=^        let entrypoint_pc = prepared)"),
            single(nested, r"^        let installation = match .*?(?=^        let snapshot = self\.)"),
        ]),
        # asset_dispatch checks direct dispatch. Preparation applies the
        # same policy. CALL_CONTRACT has its own view check in asset_nested.
        "asset_view": "\n".join([
            *functions(host, "ensure_syscall_allowed bind_authorized_deployed_contract_view_runtime_context",
                       methods=True),
            single(host, r"^    fn prepare_syscall\(.*?(?=^        // Consensus hosts never receive )"),
            *functions(executor, "resolve_prepared_contract_view_entrypoint"),
            *functions(policy, "authorize_prepared_contract_view_selector"),
            # Earlier branches take precedence over the ledger-write group.
            single(syscalls, r"^pub const fn registered_syscall_access\(.*?"
                             r"^        return Some\(SyscallAccess::Dynamic\);$"),
            single(syscalls, r"^pub const fn syscall_access\(.*?^\}$"),
        ]),
        # asset_transaction pins the non-batch ContractCall arm, including
        # contract_host(0, call) and forwarding attachment_frame to the host.
        # asset_context and asset_retain cover child exit and root release.
        "asset_custody": "\n".join([
            *signed_attachment_fragments(base.parents[1], tx, norito),
            *functions(single(executor, r"^impl<'a> ExecutionFeeInput<'a> \{.*?^\}$"),
                       "new transaction", methods=True),
            single(body, r"^    fn execute_transaction_body\(.*?(?=^        #\[cfg\(test\)\])"),
            single(body, r"^        let needs_native_custody = .*?^        \) \{$"),
            single((base / "executor/executable_source.rs").read_text(),
                   r"^    pub\(super\) fn original\(.*?^    \}$"),
            single(resolved, r"^        if let Some\(frame\) = attachment_frame\.as_mut\(\) \{.*?^        \}$"),
            single(resolved, r"^        if let Some\(frame\) = attachment_frame \{.*?^        \}$"),
            *functions(attachments, "bind_attachment_custody", methods=True),
            *(single(attachments, rf"^    pub\(super\) fn {name}[<(].*?^    \}}$") for name in
              ("enter_attachment_child", "finish_attachment_child", "abort_attachment_attempt",
               "rollback_attachment_root", "finish_attachment_root", "with_attachment_invocation")),
            *functions(custody, "contract_host require_original_call require_root_authorization binding "
                       "check_exit enter_child require_rollback_unchanged exit_child with_invocation abort finish",
                       methods=True),
            single(custody, r"^impl Drop for ContractCustody<.*?^\}$"),
        ]),
        # A root Result.Err clears staged effects in finish_result_schema
        # (asset_queue). VM failure and fee-policy NoOp have separate exits.
        "asset_retain": "\n".join([
            single(resolved, r"^        let run_result = precharge_result.*?^    \}$"),
            *functions(host, "finish_contract_result ensure_execution_artifacts_are_committable "
                       "ensure_view_execution_has_no_effect_artifacts into_execution_artifacts "
                       "take_execution_artifacts drain_queued_effects_with_fallback "
                       "flush_pending_fastpq_batch", methods=True),
        ]),
        "asset_apply": "\n".join([
            single(host, r"^pub\(crate\) struct QueuedEffect \{.*?^\}$"),
            *functions(host, "validate_queued_authorization validate_effect_authorization "
                       "apply_to_transaction apply_to_transaction_with_lifecycle", methods=True),
        ]),
        # Only the ordinary Initial executor checks and their four asset
        # branches. User-provided executors have their own authority logic.
        "asset_executor": "\n".join([
            *functions(executor, "execute_borrowed_overlay_instruction "
                       "execute_instruction_with_profile_and_contract_runtime_context "
                       "execute_instruction_with_policy_context execute_instruction_within_lifecycle_origin",
                       methods=True),
            single(initial, r"^        let is_genesis = .*?^        validate_initial_native_instruction_authority\(.*?"
                            r"^        \.map_err\([^\n]+\?;$"),
            single(initial, r"^        if let Some\(reg_asset_definition\) = extract_register_asset_definition.*?"
                            r"^        if !is_genesis\n            && let Some\(mint\).*?^        \}$"),
            single(burn, r"^    if let Some\(burn\) = any\.downcast_ref::<BurnBox>.*?^    \}$"),
            single(initial, r"^        if !is_genesis\n            && let Some\(transfer_asset\) = .*?^    \}$"),
            *functions(executor, "extract_register_asset_definition extract_mint_asset extract_transfer_asset "
                       "ensure_asset_definition_registration_allowed is_initial_genesis_context "
                       "authority_has_permission authority_has_direct_permission"),
            *functions(policy, "authority_owns_asset_definition initial_authority_has_exact_permission "
                       "can_mint_asset can_burn_asset_initial can_transfer_asset "
                       "valid_contract_runtime_subject valid_contract_runtime_subject_for_admission"),
        ]),
        # The Initial checks above use the submitted key. The ordinary
        # transfer handler also checks ExactUser on the resolved source.
        # Burn resolves its balance key after the Initial permission check.
        "asset_delegation": "\n".join([
            single(assets, r"^    impl Execute for Transfer<Asset, Quantity, Account> \{.*?^    \}$"),
            *functions(assets, "execute_user_numeric_asset_transfer execute_numeric_asset_movement",
                       methods=True),
            single(assets, r"^        fn transaction_user\(.*?^        \}$"),
            single(assets, r"^    impl PreparedNumericAssetMovement \{.*?"
                           r"^        fn prepare_with_scope\(.*?^        \}$"),
            single(assets, r"^        fn authority_policy\(.*?^        \}$"),
            single(assets, r"^    pub\(in crate::smartcontracts::isi\) fn "
                           r"ensure_user_numeric_asset_source_authority\(.*?^    \}$"),
            single(assets, r"^    impl Execute for Burn<Quantity, Asset> \{.*?^    \}$"),
        ]),
        # Native balance resolution is separate from the syscall's scope
        # selection. In particular a global definition has no confined home.
        "asset_debit_scope": "\n".join([
            *functions(state, "resolve_asset_id_for_current_scope resolve_asset_id_for_scope_hint "
                       "resolve_asset_scope_for_hint confined_asset_home ensure_confined_asset_route",
                       methods=True),
            *functions((base / "read_scope.rs").read_text(), "confined_home"),
        ]),
        "asset_native": "\n".join([
            single((base / "executor/attachment_direct.rs").read_text(),
                   r"^pub\(super\) fn apply_authorized_instruction\(.*?^\}$"),
            *functions(isi, "execute_borrowed_instruction native_handler dispatch_instruction"),
            single(isi, r"^impl NativeRegistration \{.*?^\}$"),
            single(isi, r"^impl NativeInstructionTable \{.*?^\}$"),
            single(isi, r"^macro_rules! define_instruction_handlers \{.*?^            \}\);$"),
            *(single(isi, rf"^    dispatch_instruction::<{kind}>,$")
              for kind in ("RegisterBox", "MintBox", "BurnBox", "TransferBox",
                           "Mint<Quantity, Asset>", "Burn<Quantity, Asset>", "Transfer<Asset, Quantity, Account>")),
            *(single(isi, rf"^impl Execute for {kind}Box \{{.*?^\}}$")
              for kind in ("Register", "Mint", "Burn", "Transfer")),
        ]),
        # Standalone signed ContractCall, through the disposable transaction.
        "asset_transaction": "\n".join([
            # Track the borrowed input from validation to the overlay,
            # including the conversion from the accepted owner.
            *functions(tx, "accept_borrowed_entrypoint_at_time admitted "
                       "validate_entrypoint_with_signature_check", methods=True),
            single(tx, r"^pub\(crate\) struct AdmittedEntrypoint<'tx>\([^\n]+;\n\n"
                       r"impl<'tx> AdmittedEntrypoint<'tx> \{.*?^\}$"),
            *functions(tx, "execute_accepted_transaction_in_overlay validate_transaction_with_runtime_executor",
                       methods=True),
            single(signed, r"^        let signed = &crate::executor::ExecutionFeeInput::new.*?"
                           r"^            Executable::ContractCall\(call\) => \{.*?^            \}$"),
            single(signed, r"^        Self::validate_transaction_with_runtime_executor\(.*?^    \}$"),
            *functions(executor, "execute_transaction_with_fee_input execute_contract_invocation", methods=True),
            single(body, r"^            \(\n                Self::Initial \| Self::UserProvided\(_\),\n"
                         r"                executable_source::Body::ContractCall\(call\),.*?^            \}$"),
        ]),
        # Only the principal transaction drops on rejection. Rejection fees
        # and penalties can be applied separately after the child is dropped.
        "asset_commit": "\n".join([
            single(attempt, r"^    let mut attempt = OutputTransaction::new\(state\).*?"
                            r"^    let mut result = match admitted \{$"),
            single(attempt, r"^            None => match StateBlock::execute_accepted_transaction_in_overlay\(.*?"
                            r"^    if let Err\(reason\) = result \{.*?^    \}$"),
            single(attempt, r"^    let callback_capture = .*?^    let \(row, apply\) = .*?^    \};$"),
            single(attempt, r"^    if apply \{.*?^\}$"),
            single(owner, r"^struct OutputTransaction<.*?^\}$"),
            single(owner, r"^impl<'block, 'state> OutputTransaction<.*?^\}$"),
            # Dropping the State child and its witness is the whole rollback.
            # The proof cache is lent outside the World journal and stays
            # private only through its staged copy.
            *functions(state, "initialize_transaction", methods=True),
            single(staged, r"^pub struct TransactionConfig<.*?(?=^#\[cfg\(test\)\]\nmod tests \{$)"),
            single(apply, r"^        if let transaction_config::ProofDedup::Output\(cache\) = .*?^        \}$"),
            prepare,
            single(apply, r"^        \*committed_fragments \+= 1;.*?^        world\.apply\(\);$"),
        ]),
    }


def runtime_fragments(crates: Path) -> dict[str, str]:
    """Track the production host separately from the verifier's symbolic syscalls."""
    base = crates / "iroha_core/src"
    core = (base / "smartcontracts/ivm/host.rs").read_text()
    carrier = (base / "smartcontracts/ivm/host/generic_carrier.rs").read_text()
    gas = (base / "gas.rs").read_text()
    price, = functions(gas, "meter_instruction_without_proof_attachment")
    prepare, = functions(core, "prepare_syscall", methods=True)
    selectors = single(prepare, r"^        // Consensus hosts never receive .*?"
                                r"(?=^        if let Some\(quote\) = response_quote \{)")
    vm = crates / "ivm/src"
    model = crates / "iroha_data_model/src"
    default = (vm / "host.rs").read_text()
    ids = (model / "asset/id.rs").read_text()
    asset = (model / "asset/definition.rs").read_text()
    amounts = (model / "isi/mint_burn.rs").read_text()
    numeric = (crates / "iroha_primitives/src/numeric.rs").read_text()
    frames = (crates / "iroha_primitives/src/numeric_abi.rs").read_text()
    quantity = single(frames, r"^impl QuantityValueV1 \{.*?^\}$")
    norito = (crates / "norito/src/lib.rs").read_text()
    framing = (crates / "norito/src/core.rs").read_text()
    dispatch = single(core, r"^    fn syscall\(.*?^    \}$")
    snapshot, finish = functions(core, "snapshot_nested_contract_call finish_nested_contract_call",
                                 methods=True)
    return {
        "asset_dispatch": "\n".join([
            single(dispatch, r"^    fn syscall\(.*?^            match number \{$"),
            *(single(dispatch, rf"^                ivm::syscalls::SYSCALL_{name} => \{{.*?^                \}}$")
              for name in ("REGISTER_ASSET", "MINT_ASSET", "BURN_ASSET", "TRANSFER_ASSET_SCOPED")),
            single(dispatch, r"^        self\.ensure_output_budget\(\)\?;\n        result$"),
            # The scoped transfer also has a preflight with an optional r14.
            single(core, r"^            ivm::syscalls::SYSCALL_TRANSFER_ASSET_SCOPED => \{.*?^            \}$"),
        ]),
        # Non-carrier C10 reaches the access gate in asset_view. Keep
        # earlier selectors and fallthroughs, leaving other syscall prices
        # outside this check. asset_nested_input covers the forwarding
        # predicates and the response_quote return used by scoped transfer.
        "asset_prepare": "\n".join([
            *(single(carrier, rf"^    pub\(super\) fn carrier_{name}\(.*?^        \}}$")
              for name in ("quote", "syscall")),
            *(line.partition(" =>")[0] if "syscalls::" in line else line
              for line in selectors.splitlines() if re.search(
                  r"syscalls::|^        \w|^            (?:return |_ => )", line)),
            single(prepare, r"^        if let Some\(quote\) = response_quote \{.*?^        \}\n"
                            r"(.*?^    \}$)"),
        ]),
        # asset_queue calls meter_instruction before retained output
        # reservation. A latched queue refusal is an unmetered host error,
        # so the VM's reserved path keeps the quote even after pricing.
        "asset_pricing": "\n".join([
            *(single(gas, rf"^(?:pub\(crate\) )?const BASE_{name}: [^\n]+;$")
              for name in ("REGISTER", "MINT", "BURN", "TRANSFER")),
            *functions(gas, "meter_instruction"),
            single(price, r"^fn meter_instruction_without_proof_attachment\(.*?^    let any = [^\n]+;$"),
            *(single(price, rf"^    if let Some\({name}\) = any\.downcast_ref::<.*?^    \}}$")
              for name in ("reg", "mint", "burn", "xfer")),
            single(core, r"^impl HostOutputBudgetViolation \{.*?^\}$"),
            *functions((crates / "ivm_abi/src/error.rs").read_text(), "metered_gas split_metered", methods=True),
        ]),
        "asset_pointers": "\n".join([
            single(default, r"^            crate::syscalls::SYSCALL_INPUT_PUBLISH_TLV => \{.*?^            \}$"),
            single((vm / "host/stateless_memory.rs").read_text(),
                   r"^pub\(super\) fn publish_input<.*?^\}$"),
            *functions(default, "resolve_literal_pointer", methods=True),
            *functions(core, "decode_pointer_tlv decode_tlv_typed decode_tlv_blob decode_quantity", methods=True),
            *functions((crates / "ivm_abi/src/codec.rs").read_text(),
                       "decode_canonical_norito decode_canonical_norito_with_limits"),
            # Account, asset and owning-domain payloads must consume the
            # exact typed frame and re-encode to the same canonical bytes.
            # The serializers and comparison writer remain dependencies.
            *functions(norito, "decode_canonical_for_admission decode_canonical_with_limits "
                       "decode_canonical_with_limits_into_slot checked_canonical_header "
                       "decode_canonical_with_scopes_into_slot checked_uncompressed_payload "
                       "verify_exact_frame_with_layout_code"),
            *functions(framing, "plain_payload check_schema require_uncompressed exact_payload verified_payload",
                       methods=True),
            *functions(framing, "payload_without_leading_padding decode_field_canonical_into_slot"),
        ]),
        "asset_quantity": "\n".join([
            single(frames, r"^pub const QUANTITY_SCHEMA_HASH_V1: .*?^pub const MAX_QUANTITY_FRAME_BYTES_V1: [^\n]+;$"),
            *functions(quantity, "into_quantity decode_frame decode_frame_observed", methods=True),
            *functions(frames, "validate_frame_header validate_frame decode_frame_observed "
                       "decode_int_body decode_scaled_body_observed"),
            *functions(numeric, "from_canonical_numeric", methods=True),
        ]),
        "asset_scope": "\n".join([
            *functions(core, "transfer_scope_for_policy"),
            *functions(core, "transfer_balance_policy instruction", methods=True),
            single(core, r"^    fn asset_balance_policy\([^;]*?\) -> Result<AssetBalancePolicy, ivm::VMError> "
                         r"\{.*?^    \}$"),
            single(asset, r"^    pub enum AssetBalancePolicy \{.*?^    \}$"),
            single(ids, r"^    pub enum AssetBalanceScope \{.*?^    \}$"),
            *functions(ids, "new of with_scope", methods=True),
        ]),
        "asset_model": "\n".join([
            # The principal verifier pin also covers the shared ivm_registration module.
            single(numeric, r"^pub const MAX_DECIMAL_SCALE: [^\n]+;$"),
            *(single(numeric, rf"^    pub const fn {name}\(.*?^    \}}$")
              for name in ("unconstrained", "try_fractional")),
            single(asset, r"^pub const MAX_ASSET_NAME_LEN: [^\n]+;$"),
            *functions(asset, "validate_asset_name"),
            single(asset, r"^    pub enum Mintable \{.*?^    \}$"),
            single(asset, r"^    pub struct AssetDefinition \{.*?^    \}$"),
            *functions(asset, "new", methods=True),
            single((model / "isi/register.rs").read_text(), r"^impl Register<AssetDefinition> \{.*?^\}$"),
            *(single(amounts, rf"^impl {name}<Quantity, Asset> \{{.*?^\}}$") for name in ("Mint", "Burn")),
            single((model / "isi/transfer.rs").read_text(), r"^impl Transfer<Asset, Quantity, Account> \{.*?^\}$"),
        ]),
        "asset_queue": "\n".join([
            *functions(core, "effect_authority queue_instruction enqueue_priced_instruction "
                       "stage_queued_syscall drain_queued_effects finish_result_schema", methods=True),
            # Save and restore the caller context, and on rollback discard
            # nested effects and clip the lookup bound to the retained prefix.
            single(snapshot, r"^            authority: self\.authority\.clone\(\),.*?^            queued_len: [^\n]+,$"),
            single(finish, r"^        self\.authority = authority;.*?"
                           r"^        if matches!\(outcome, NestedContractCallOutcome::Commit\) \{.*?^        \}$"),
            single(finish, r"^        self\.queued\.truncate\([^\n]+\n"
                           r"        self\.asset_definition_queue_end = [^\n]+;$"),
        ]),
        "asset_admission": "\n".join([
            single(core, r"^impl std::io::Write for BoundedCountingWriter \{.*?^\}$"),
            *functions(core, "try_reserve_output try_reserve_serialized_output "
                       "ensure_output_measurement ensure_output_budget", methods=True),
            single(snapshot, r"^        let output_count_before = .*?^        let output_violation_before = [^\n]+;$"),
            single(finish, r"^        let preserve_reads = matches!\(outcome, .*?"
                           r"(?=^        let NestedContractCallJournal \{)"),
            single(finish, r"^        self\.instruction_queue_count = .*?^        Ok\(\(\)\)$"),
        ]),
        # check_state_evidence covers the complete finish_nested_contract_call
        # body. Pin how its undo journal is opened and populated at each
        # active level and how the default host handles the matching scope.
        "asset_journal": "\n".join([
            single(snapshot, r"^        let journal_depth = .*?(?=^            authority: )"),
            single(snapshot, r"^            journal_depth,\n            durable_read_paths_complete: [^\n]+,$"),
            *functions(core, "with_access_logging journal_durable_state_before_write "
                       "insert_access_read_key insert_access_write_key insert_access_durable_read_path "
                       "log_state_read_key log_state_write_key", methods=True),
            *functions(default, "begin_forwarded_call commit_forwarded_call rollback_forwarded_call",
                       methods=True),
        ]),
        **application_fragments(base, core),
    }


def fragments(root: Path) -> dict[str, str]:
    crates = root / "crates"
    abi = crates / "ivm_abi/src"
    verifier = crates / "kotodama_lang/src/verify/bytecode"
    image = (verifier / "image.rs").read_text()
    builtins = (verifier.parent / "builtins.rs").read_text()
    executor = (verifier / "executor.rs").read_text()
    metadata = (abi / "metadata.rs").read_text()
    syscalls = (abi / "syscalls.rs").read_text()
    flow = (ROOT / "formal/SoraSwap/CodeFlow.lean").read_text()
    dispatch = (ROOT / "formal/SoraSwap/CodeDispatch.lean").read_text()
    ids = set()
    for label, source in (("services", flow), ("excluded", dispatch)):
        values = single(source, rf"^def {label} := \[[^\]]+\]").split("[", 1)[1][:-1]
        ids.update(int(n, 0) for n in values.split(","))
    constants = [(name, int(v, 0)) for name, v in
                 re.findall(r"^pub const SYSCALL_(\w+): u32 = (\w+);$", syscalls, re.M)]
    selected = sorted((number, name) for name, number in constants if number in ids)
    if set(number for number, _ in selected) != ids:
        raise ValueError("missing C10 syscall declaration")
    host = (verifier / "syscalls.rs").read_text()
    identity = (crates / "iroha_data_model/src/smart_contract.rs").read_text()
    return {
        **runtime_fragments(crates),
        "binding": "\n".join([
            single((abi / "contract_call.rs").read_text(),
                   r"^pub const MAX_CONTRACT_CALL_BINDING_BYTES_V1.*?^impl ContractCallBindingV1 \{.*?^\}"),
            single(identity, r"^pub const CONTRACT_CODE_HASH_DOMAIN:.*?^pub fn contract_code_hash\(.*?^\}"),
            single(builtins, r"^pub\(super\) fn call_signature\(.*?^\}"),
            single(host, r"^            syscalls::SYSCALL_ALLOC => \{.*?^            \}"),
            *(single(host, rf"^    fn {name}\(.*?^    \}}")
              for name in ("nested_call", "state_get", "value_decode")),
        ]),
        "principal": "\n".join([
            single(host, r"^            syscalls::SYSCALL_INPUT_PUBLISH_TLV => match .*?^            \},"),
            single(host, r"^            syscalls::SYSCALL_REGISTER_ASSET => \{.*?^            \}"),
            single(host, r"^            syscalls::SYSCALL_TRANSFER_ASSET_SCOPED => \{.*?"
                         r"^            syscalls::SYSCALL_MINT_ASSET .*?^            \}"),
            single((crates / "iroha_data_model/src/asset/definition.rs").read_text(),
                   r"^pub mod ivm_registration \{.*?^\}"),
        ]),
        "context": "\n".join(single(host, rf"^        syscalls::SYSCALL_{name} => [^\n]+$")
                             for name in ("GET_AUTHORITY", "SYSVAR_CONTRACT_SUBJECT")),
        "calls": repr(selected),
        "opcodes": single((abi / "instruction.rs").read_text(), r"^pub mod wide \{.*?^\}"),
        "decode": single(image, r"^fn words\(.*?^\}") + single(image, r"^fn decode_c10\(.*?^\}") +
                  single(image, r"^impl Image \{.*?^\}"),
        "sections": "\n".join(single(metadata, rf"^(?:pub struct |fn ){name}\b.*?^\}}") for name in
                              ("EmbeddedEntrypointDescriptor", "EmbeddedContractInterfaceV1",
                               "parse_program_sections", "parse_contract_interface_section",
                               "parse_literal_section")),
        "control": "\n".join(single(executor, rf"^    fn {name}\(.*?^    \}}")
                             for name in ("call", "leave", "step")),
        "queue": "\n".join([
            single((verifier.parent / "state.rs").read_text(), r"^impl Ledger \{.*?^\}"),
            single(builtins, r"^pub\(super\) fn nested_call\(.*?^\}"),
            single(builtins, r'^    let title = "the asset definition has an available transfer scope";.*?'
                             r"^    queue_instruction\(machine, state, Builtin::TransferAsset, values\)\?;$"),
            single((verifier / "compare.rs").read_text(), r"^    fn returned\(.*?^    \}"),
        ]),
        "abort": single((verifier / "syscalls.rs").read_text(),
                        r"^            syscalls::SYSCALL_CONTRACT_ABORT => [^\n]+$"),
    }


def review(root: Path) -> None:
    actual = {key: sha256(value.encode()).hexdigest() for key, value in fragments(root).items()}
    if actual != ABI_REVIEW:
        changed = sorted(set(actual) ^ set(ABI_REVIEW) |
                         {k for k in actual if actual[k] != ABI_REVIEW.get(k)})
        raise ValueError(f"review Iroha C10 instruction model: {', '.join(changed)}")
    c10_header.review(root)


def outgoing(pc: int, word: int) -> tuple[int, ...]:
    tag = word >> 24
    operand = word & 0xFFFFFF
    if tag in (0x48, 0x49) or (tag == 0x60 and word & 255 == 4) or (tag == 0x62 and operand == 4):
        return ()
    if tag in (0x40, 0x41, 0x42):
        return pc + 1, pc + ((word & 255) ^ 128) - 128
    if tag == 0x46:
        target = pc + ((word & 65535) ^ 32768) - 32768
        return (target, pc + 1) if operand >> 16 else (target,)
    return (pc + 1,)


def service(word: int) -> int | None:
    if word >> 24 == 0x60:
        return word & 255
    if word >> 24 == 0x62:
        return word & 0xFFFFFF
    return None


def paths(edges: list[tuple[int, ...]], words: list[int], start: int) -> dict[int, list[int]]:
    targets = {i: op for i, w in enumerate(words) if (op := service(w)) in BITS}
    return witnesses(edges, targets, start)


def witnesses(edges: list[tuple[int, ...]], targets: dict[int, int], start: int) -> dict[int, list[int]]:
    work = deque([start])
    prior = {start: start}
    found = {}
    while work:
        pc = work.popleft()
        code = targets.get(pc)
        if code is not None and code not in found:
            history = []
            end = pc
            while end != start:
                history.append(end)
                end = prior[end]
            found[code] = history[::-1]
        for dest in edges[pc]:
            if dest not in prior:
                prior[dest] = pc
                work.append(dest)
    return found


def closure(edges: list[tuple[int, ...]], words: list[int]) -> list[int]:
    flags = [BITS.get(service(word), 0) for word in words]
    return propagate(edges, flags)


def propagate(edges: list[tuple[int, ...]], seeds: list[int]) -> list[int]:
    flags = seeds.copy()
    work = deque(i for i, m in enumerate(flags) if m)
    parents = [[] for _ in flags]
    for pc, targets in enumerate(edges):
        for target in targets:
            if not 0 <= target < len(flags):
                raise ValueError(f"out of bounds jump at byte PC {4 * pc}")
            parents[target].append(pc)
    while work:
        child = work.popleft()
        for pc in parents[child]:
            new = flags[pc] | flags[child]
            if flags[pc] != new:
                flags[pc] = new
                work.append(pc)
    return flags


@dataclass(frozen=True)
class Proof:
    source: str
    methods: list[str]
    words: int
    paths: int


def pack(flags: list[int]) -> int:
    # Base 32 packs exactly five bits per PC, starting at the low end.
    return int("".join("0123456789abcdefghijklmnopqrstuv"[m] for m in reversed(flags)), 32)


def image(index: int, owner: str, raw: bytes) -> Proof:
    if not re.fullmatch(r"[a-z0-9_]+\.[a-z0-9_]+", owner):
        raise ValueError("invalid contract identifier")
    _, offset, methods = code_header.parse(raw)
    words = [w for w, in struct.iter_unpack("<I", raw[offset:])]
    edges = [outgoing(i, word) for i, word in enumerate(words)]
    flags = closure(edges, words)
    labels = pack(flags)
    roots, routes = [], []
    count = 0
    for method, address in methods:
        start = address // 4
        proofs = paths(edges, words, start)
        if sum(BITS[s] for s in proofs) != flags[start]:
            raise ValueError(f"{owner}.{method}: path and closure disagree")
        count += len(proofs)
        roots.append(f'⟨"{method}",{address},{flags[start]}⟩')
        routes.append("[" + ",".join(f"({s},{path})" for s, path in proofs.items()) + "]")
    value = "0x" + raw[::-1].hex()
    i = index
    src = f"""
def raw{i} : File := ⟨"{owner}",{len(raw)},{value},{offset}⟩
def roots{i} : List Root := [{','.join(roots)}]
def routes{i} : List Routes := [{','.join(routes)}]
def labels{i} : Nat := {labels:#x}
theorem certified{i} : Certified raw{i} roots{i} :=
  certify labels{i} {(len(words) - 1).bit_length()} routes{i}
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
"""
    return Proof(src, [f"{owner}.{name}" for name, _ in methods], len(words), count)


def projection(images: Images, snapshot: Snapshot, nodes: dict[str, access.Function],
               compared: list[str]) -> tuple[str, str]:
    proofs = [image(i, key, bytes.fromhex(file["artifact_hex"]))
              for i, (key, file) in enumerate(images.files.items())]
    labels = [m for proof in proofs for m in proof.methods]
    public = sorted(name for name, node in nodes.items() if node.kind != "private")
    if not proofs or sorted(labels) != public or sorted(compared) != public:
        raise ValueError("embedded entrypoints, public plans and compared functions disagree")
    n = len(proofs)
    forward = [public.index(m) for m in labels]
    backward = [labels.index(m) for m in public]
    names = tuple(f"certified{i}" for i in range(n))
    loaded = ",".join(f"⟨raw{i},roots{i},certified{i}⟩" for i in range(n))
    lines = [
        "import Lean", "import SoraSwap.CodeTrace",
        "set_option Elab.async false",
        "set_option maxRecDepth 32768", "set_option maxHeartbeats 30000000",
        "open SoraSwap.CodeImage",
        *(proof.source for proof in proofs),
        *access.bundle_declarations(nodes, snapshot.origins()),
        "set_option maxRecDepth 32768", "set_option maxHeartbeats 30000000",
        "open SoraSwap.CodePolicy",
        f"def compiled : List Loaded := [{loaded}]",
        "theorem controlFlow : Verified compiled bundle :=",
        f"  verified checked {forward} {backward} (by decide +kernel) (by decide +kernel)",
        "theorem instructionCoverage : SoraSwap.CodeDispatch.Coverage compiled bundle :=",
        "  SoraSwap.CodeDispatch.coverage controlFlow (by decide +kernel)",
        "theorem instructionTrace : SoraSwap.CodeTrace.Result compiled bundle :=",
        "  SoraSwap.CodeTrace.verified instructionCoverage (by decide +kernel) (by decide +kernel) checked",
        access.theorem_audit((*names, "controlFlow", "instructionCoverage", "instructionTrace")),
    ]
    words = sum(p.words for p in proofs)
    witnesses = sum(p.paths for p in proofs)
    summary = (f"Lean checked {words} instructions in {n} images, {len(labels)} entrypoints and "
               f"{witnesses} paths to principal or cross-contract calls.")
    return "\n".join(lines), summary


def verify(images: Images, snapshot: Snapshot, nodes: dict[str, access.Function],
           compared: list[str]) -> str:
    source, summary = projection(images, snapshot, nodes, compared)
    from check_code_targets import extend
    source, calls = extend(source, images, nodes)
    from check_code_sources import extend as source_writes
    source, origins = source_writes(source, images, snapshot, nodes)
    access.check_bundle(source, ROOT / "formal")
    return f"{summary} {calls} {origins}"
