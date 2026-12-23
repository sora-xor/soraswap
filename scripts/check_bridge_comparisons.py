#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Check native IVM source regions used by the two C10 bridge comparisons.

The bridge proof checks guest instructions and accepted operands. These pins
cover successful native host dispatch, typed integer decoding, public TLV
comparison and publication. They assume sufficient resources, the loaded
literal directory, memory primitives and the hash and integer libraries.
"""
import argparse
from hashlib import sha256
from pathlib import Path
import re

from check_exact_pips import functions, single

REVIEWED = {
    "dispatch": "612a6c4bba315b63d957e7c9cc810b46505da7ef12bebe1ec3e8c3b5bea23c06",
    "registers": "e642d0eb6249ee227c79199362a8d839960040ab587e5c41490e013f7ba1486f",
    "integer": "253ec1be55709b98dc01d0e88da54381e94c180fc9de5a7c66b86555e2fb9be2",
    "equality": "a4b91b0646ba684edd105990529e89def58e527b424cc916ff1adf208b5e3fda",
    "public": "251a0d3efcdaaeeeb1dc187ed5e3d790aa9bc90cd46e1d8182da7407c19cdc60",
    "publication": "d1a968b792c7f864a297cd0f19290a4285d170bfefe2f5b96bbbf1c90dc12cff",
}


def sources(iroha: Path) -> dict[str, str]:
    paths = {
        "core": "iroha_core/src/smartcontracts/ivm/host",
        "codec": "ivm/src/core_host", "default": "ivm/src/host",
        "context": "ivm/src/host/syscall_context", "quote": "ivm/src/host/syscall_quote",
        "publish": "ivm/src/host/stateless_memory", "vm": "ivm/src/ivm", "memory": "ivm/src/memory",
        "integer": "ivm/src/numeric_v1", "tlv": "ivm/src/numeric_tlv",
        "abi": "ivm_abi/src/numeric", "ids": "ivm_abi/src/syscalls", "pointer": "ivm_abi/src/pointer_abi",
        "frame": "iroha_primitives/src/numeric_abi", "big": "iroha_primitives/src/bigint",
        "number": "iroha_primitives/src/numeric",
    }
    return {key: (iroha / "crates" / f"{path}.rs").read_text(encoding="utf-8")
            for key, path in paths.items()}


def dispatch(body: str, depth: int, target: str) -> str:
    """Pin the guards, earlier match selectors and any effects after the match."""
    indent = " " * depth
    before, marker, arms = body.partition(f"\n{indent}match number {{\n")
    arms, end, after = arms.partition(f"\n{indent}}}\n")
    prior, hit, _ = arms.partition(f"{indent}    {target}")
    if not marker or not end or not hit or arms.count(target) != 1:
        raise ValueError("review bridge host dispatch")
    choices = re.findall(rf"^{indent}    (\S[^\n]*)", prior, re.MULTILINE)
    heads = [line.partition("=>")[0] for line in choices if not line.startswith(("}", "//"))]
    return before + marker + "\n".join(heads) + end + after


def reviewed(src: dict[str, str]) -> dict[str, str]:
    core, codec, default = src["core"], src["codec"], src["default"]
    native, = functions(core, "syscall", methods=True)
    compare, = functions(codec, "syscall", methods=True)
    publish, = functions(single(default, r"^impl IVMHost for DefaultHost \{.*?^\}$"),
                         "syscall", methods=True)
    context = single(src["context"], r"^impl SyscallContext for IVM \{.*?^\}$")
    execute, = functions(src["integer"], "execute")
    value = single(src["frame"], r"^impl IntValueV1 \{.*?^\}$")
    return {
        "dispatch": "\n".join([
            single(core, r"^    self, CoreHost as IvmCodecHost, [^\n]+$"),
            *(single(src["ids"], rf"^pub const SYSCALL_{name}: [^\n]+;$")
              for name in ("INT_EQ", "TLV_EQ", "INPUT_PUBLISH_TLV")),
            *(single(src["ids"], rf"^pub const fn is_{name}_syscall\(.*?^\}}$")
              for name in ("numeric_v1", "json_getter")),
            *functions(core, "is_codec_forwarded_syscall is_default_forwarded_syscall", methods=True),
            dispatch(native, 12, "forwarded if Self::is_default_forwarded_syscall"),
            dispatch(compare, 8, "syscalls::SYSCALL_TLV_EQ"),
            dispatch(publish, 8, "crate::syscalls::SYSCALL_INPUT_PUBLISH_TLV"),
            dispatch(execute, 4, "syscalls::SYSCALL_INT_EQ"),
            *(single(native, rf"^                forwarded if Self::is_{name}_forwarded_syscall\("
                             r".*?^                \}$")
              for name in ("codec", "default")),
        ]),
        "registers": "\n".join([
            *functions(context, "public_register write_register execute_numeric public_tlv", methods=True),
            *functions(src["quote"], "ensure_public_register public_register", methods=True),
            *functions(src["vm"], "register set_register ensure_public_register", methods=True),
            single(src["abi"], r"^pub const NUMERIC_RESULT_REGISTER: [^\n]+;$"),
        ]),
        # INT_EQ decodes both operands as signed integers. The boolean result
        # replaces r10 only, unlike a numeric operation returning a status.
        "integer": "\n".join([
            single(execute, r"^        syscalls::SYSCALL_INT_EQ\b.*?^        \}$"),
            *functions(src["integer"], "decode_int_register charge_additive comparison publish_bool"),
            single(src["big"], r"^impl Ord for BigInt \{.*?^\}$"),
            single(src["tlv"], r"^const OUTER_HEADER_BYTES: .*?^const OUTER_HASH_BYTES: [^\n]+;$"),
            single(src["tlv"], r"^impl AuthenticatedFrame \{.*?^\}$"),
            *functions(src["tlv"], "snapshot_metered decode_int_metered finish_observed_decode"),
            *functions(value, "decode_frame_observed into_int", methods=True),
            single(src["frame"], r"^pub const INT_SCHEMA_HASH_V1: .*?^\];$"),
            *(single(src["frame"], rf"^pub const {name}: [^\n]+;$")
              for name in ("NUMERIC_FRAME_HEADER_BYTES_V1", "MAX_INT_FRAME_BYTES_V1")),
            *(single(src["number"], rf"^pub const {name}: [^\n]+;$")
              for name in ("MAX_MANTISSA_BITS", "MAX_MANTISSA_BYTES")),
            *functions(src["frame"], "validate_frame_header validate_frame "
                       "decode_frame_observed decode_int_body"),
            *functions(src["big"], "from_twos_bytes to_twos_bytes", methods=True),
        ]),
        # TLV_EQ compares tag, version and payload. The guest evidence is
        # responsible for requiring account operands and excluding nulls.
        "equality": single(compare, r"^            syscalls::SYSCALL_TLV_EQ => \{.*?^            \}$"),
        "public": "\n".join([
            single(src["pointer"], r"^pub enum PointerType \{.*?^\}$"),
            single(src["pointer"], r"^const ABI_V1_POINTER_TYPES: .*?^\];$"),
            *functions(src["pointer"], "from_u16", methods=True),
            *functions(src["pointer"], "is_type_allowed_for_policy validate_tlv_bytes"),
            *functions(src["vm"], "is_validated_literal_pointer ensure_public_memory ensure_owned_tlv_range "
                       "ensure_owned_public_tlv_range inspect_owned_public_tlv_header validate_tlv",
                       methods=True),
            *(single(src["memory"], rf"^    pub const {name}: [^\n]+$")
              for name in ("HEAP_START", "INPUT_START", "INPUT_SIZE")),
        ]),
        # INPUT_PUBLISH_TLV may preserve an existing pointer or copy a literal.
        "publication": "\n".join([
            single(publish, r"^            crate::syscalls::SYSCALL_INPUT_PUBLISH_TLV => \{"
                            r".*?^            \}$"),
            single(src["publish"], r"^pub\(super\) fn publish_input<.*?^\}$"),
            *functions(default, "resolve_literal_pointer", methods=True),
            *functions(context, "is_validated_literal_pointer clone_tlv alloc_encoded_host_tlv",
                       methods=True),
            *functions(src["vm"], "clone_tlv alloc_input_tlv alloc_host_tlv", methods=True),
        ]),
    }


def check(src: dict[str, str]) -> None:
    actual = {name: sha256(body.encode()).hexdigest() for name, body in reviewed(src).items()}
    if actual != REVIEWED:
        changed = sorted(k for k in actual.keys() | REVIEWED.keys() if actual.get(k) != REVIEWED.get(k))
        raise ValueError(f"review native C10 bridge comparisons {changed}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("iroha", type=Path)
    check(sources(parser.parse_args().iroha))
    print("Checked native C10 bridge integer and TLV comparisons and pointer publication")
