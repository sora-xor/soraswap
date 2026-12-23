#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Detect changes in the reviewed Kotodama IR lowering used by FillHeap."""
from hashlib import sha256
from pathlib import Path
import re
import sys

# The contract and record projection are pinned by check_swap_arithmetic.
# Each digest covers complete Rust functions, including the failure blocks.
# Re-evaluate the corresponding proof and boundary tests before updating it.
GROUPS = {
    "flatten": (
        "append_value_word_types", "runtime_value_word_types",
        "collect_function_value_words", "rebuild_function_value_from_words",
        "list_layout_for_type",
    ),
    "address": (
        "emit_load64_imm", "emit_store64_imm", "emit_list_allocation",
        "emit_list_slot_base", "emit_list_word_address",
    ),
    "elements": (
        "load_list_element", "store_list_element", "lower_list_literal",
        "lower_list_try_push",
    ),
}
REVIEWED = {
    "flatten": "0a66d8140407dbf41674707a89623713ca4bd885f06f0f67dcae4f3b96fd31dd",
    "address": "2ed748751d54fc033d94a9a6a9185eb600f3828ff6a46c42cc00f44a1dbecb79",
    "elements": "94581b2abbe4d77b293d5f1ba45ed3ac581e27b156bdf871cc72877db817bf4f",
}


def digest(ir: str, functions: tuple[str, ...]) -> str:
    selected = []
    for name in functions:
        bodies = re.findall(rf"^fn {name}\(.*?^\}}$", ir, re.MULTILINE | re.DOTALL)
        if len(bodies) != 1:
            raise ValueError(f"expected one compiler definition of {name}")
        selected.append(bodies[0])
    return sha256("\n".join(selected).encode()).hexdigest()


def check(ir: str) -> None:
    for group, functions in GROUPS.items():
        if digest(ir, functions) != REVIEWED[group]:
            raise ValueError(f"review the {group} lowering against FillHeap.lean")


if __name__ == "__main__":
    root = Path(sys.argv[1])
    check((root / "crates/kotodama_lang/src/ir.rs").read_text())
    print("Checked list allocation, tuple layout, append and load lowering for DLMM fills")
