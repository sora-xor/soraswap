#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Check the native C10 bridge storage endpoints against reviewed Iroha sources.

Reuse the scoped path and GET/SET pins in check_state_evidence. The additional
regions cover the relative StatePath carrier, typed record and word-table ABI,
and host access to the current overlay. These are drift controls. They assume
the loaded interface, memory and hash primitives, the schema identities,
sufficient resources and an authenticated contract instance and opening.
Staging a SET does not imply transaction commit.
"""
import argparse
from hashlib import sha256
from pathlib import Path

import check_state_evidence as state
from check_bridge_comparisons import dispatch
from check_exact_pips import functions, single

SHARED = ("hash", "point_size", "record", "values", "key", "paths", "core")
REVIEWED = {
    **{name: state.REVIEWED[name] for name in SHARED},
    "dispatch": "e47ae2328f8192a9cd60fdf554366256b207b1cfb8bdd0e8ce40bb6bcdc4a540",
    "relative": "ddfc3608ef24a8b98e6b7eb27caed3c42c10aaf8ef4c658c00d29d52b7c676f2",
    "text": "ae1a87caea99e50c1a0c6b7ed7f2a3eb2ee6ac00e6ef3b63fa7b769d7135efa0",
    "frame": "47b946871bfcbb95b0b2cdae887cbea775b9a4c2060823f9ba5612b3247fedf3",
    "access": "7b772a9a4b8f5da6d2c1e54cbc21a12a8c32dfcffe449271a13314e4d106a5e9",
    "tables": "57a67e75e0b8155144b9e9609f3a64d0a04005dce98b105d4870d1b333be2338",
}


def sources(iroha: Path) -> dict[str, str]:
    def load(path: str) -> str:
        return (iroha / "crates" / f"{path}.rs").read_text(encoding="utf-8")

    shared = state.iroha_sources(iroha)
    host = load("iroha_core/src/smartcontracts/ivm/host")
    codec = load("ivm/src/core_host")
    declarations = load("ivm/src/host")
    ids = load("ivm_abi/src/syscalls")
    values = load("ivm/src/state_value")
    path = load("iroha_model_base/src/state_path")
    norito = load("norito/src/core")
    native, = functions(host, "syscall", methods=True)
    forwarded, = functions(codec, "syscall", methods=True)
    return {
        **{name: shared[name] for name in SHARED},
        "dispatch": "\n".join([
            *(single(ids, rf"^pub const SYSCALL_{name}: [^\n]+;$")
              for name in ("STATE_GET", "STATE_SET", "STATE_DEL", "STATE_HAS", "STATE_LEN",
                           "STATE_COUNT", "STATE_SCAN", "BUILD_PATH_KEY_NORITO",
                           "STATE_VALUE_ENCODE", "STATE_VALUE_DECODE", "CONTRACT_ABORT",
                           "TLV_EQ", "GET_AUTHORITY", "INPUT_PUBLISH_TLV", "ALLOC", "INT_EQ",
                           "QUANTITY_SUB", "QUANTITY_LE", "QUANTITY_GT")),
            *functions(host, "is_codec_forwarded_syscall", methods=True),
            dispatch(native, 12, "forwarded if Self::is_codec_forwarded_syscall"),
            single(native, r"^                forwarded if Self::is_codec_forwarded_syscall\("
                           r".*?^                \}$"),
            dispatch(forwarded, 8, "syscalls::SYSCALL_STATE_VALUE_DECODE"),
        ]),
        # 0x56 returns the unscoped StatePath. Its suffix encodes only the
        # NoritoBytes payload (the complete typed key record).
        "relative": "\n".join([
            single(ids, r"^pub const STATE_MAX_PATH_BYTES: .*?^    \+ core::mem::size_of::<u64>\(\);$"),
            single(ids, r"^pub const STATE_MAP_MAX_KEY_BYTES: .*?^    \+ core::mem::size_of::<u64>\(\);$"),
            single(load("iroha_model_base/src/name"), r"^pub const MAX_NAME_BYTES: [^\n]+;$"),
            single(forwarded, r"^            syscalls::SYSCALL_BUILD_PATH_KEY_NORITO => \{"
                              r".*?^            \}$"),
            *functions(codec, "decode_tlv decode_name_payload resolve_code_tlv_addr "
                       "resolve_literal_pointer", methods=True),
            *functions(declarations, "declared_state_map_key_type resolve_declared_state_path "
                       "validate_declared_state_path validate_declared_state_value_payload "
                       "validate_state_path validate_state_value_payload_len"),
        ]),
        # StatePath is a nominal string. Its compact length can occupy two
        # bytes on the map path, including for a one-character Name key.
        "text": "\n".join([
            single(path, r"^pub const MAX_STATE_PATH_BYTES: .*?^impl From<&Name> for StatePath \{.*?^\}$"),
            single(norito, r"^macro_rules! impl_text_payload \{.*?^impl_text_payload!\(&str\);$"),
            single(norito, r"^    pub const COMPACT_LEN: [^\n]+;$"),
            single(norito, r"^pub const fn default_encode_flags\(\).*?^\}$"),
            *functions(norito, "effective_layout_flags compact_len_enabled_for_flags "
                       "write_len_with_flags write_varint_len encode_varint note_compact_len_emitted "
                       "compact_len_used finalized_encode_flags"),
        ]),
        "frame": "\n".join([
            *functions(load("ivm_abi/src/codec"), "encode_canonical_norito decode_canonical_norito "
                       "decode_canonical_norito_with_limits"),
            *functions(load("norito/src/lib"), "encode_canonical encode_canonical_with_prefix "
                       "decode_canonical_for_admission decode_canonical_with_limits "
                       "decode_canonical_with_limits_into_slot decode_canonical_with_scopes_into_slot "
                       "verify_exact_frame_with_layout_code"),
            *(single(norito, rf"^pub const {name}: [^\n]+;$")
              for name in ("MAGIC", "VERSION_MAJOR", "VERSION_MINOR")),
            single(norito, r"^    pub const SIZE: usize = 4 \+ 1 \+ 1 .*?^\}$"),
            single(norito, r"^pub const fn archived_payload_align<T>\(\).*?^\}$"),
            single(norito, r"^const fn payload_alignment_padding_for_align\(.*?^\}$"),
            *functions(norito, "to_bytes_in_with_prefix payload_padding_for payload_alignment_padding_for"),
            single(norito, r"^impl Header \{\n    /// Create a new header .*?"
                           r"^    fn write\(&self, mut w: impl Write\).*?^    \}$"),
        ]),
        "access": "\n".join([
            *functions(host, "decode_durable_state_path_payload decode_durable_state_path expect_tlv "
                       "load_state_value durable_state_base_or_live_value_len durable_state_base_or_live_get "
                       "ensure_raw_durable_state_path_allowed try_reserve_durable_state_update", methods=True),
            load("iroha_core/src/smartcontracts/ivm/host/contract_state_namespace"),
        ]),
        # 0x10035 stores the complete typed pointer as an atom. 0x10036
        # rematerializes it and places the LE64 handle after a zero pad byte.
        "tables": "\n".join([
            *(single(forwarded, rf"^            syscalls::SYSCALL_STATE_VALUE_{op} => \{{.*?^            \}}$")
              for op in ("ENCODE", "DECODE")),
            *functions(values, "load_tlv load_expected_tlv decode_schema decode_canonical_norito "
                       "validate_state_pointer_atom validate_state_atoms_recursive validate_state_atom_stream "
                       "schema_for_embedded_state_type table_words encode_tlv encode_state_node "
                       "encode_state_value plan_state_atoms materialize_state_words decode_state_value"),
        ]),
    }


def check(src: dict[str, str]) -> None:
    actual = {name: sha256(region.encode()).hexdigest() for name, region in src.items()}
    changed = sorted(k for k in actual.keys() | REVIEWED.keys() if actual.get(k) != REVIEWED.get(k))
    if changed:
        raise ValueError(f"review native C10 bridge storage {changed}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("iroha", type=Path)
    check(sources(parser.parse_args().iroha))
    print("Checked native C10 bridge state paths, GET/SET and typed value tables")
