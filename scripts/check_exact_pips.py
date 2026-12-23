#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Check source correspondence for exact ratios and options payout arithmetic."""

import argparse
from hashlib import sha256
from pathlib import Path
import re
import subprocess
import tempfile
from typing import NamedTuple

from verify_contract_proofs import ROOT, permission_tokens

REVIEWED = {
    "projection": "8a2053db44fb08d047f98f9287b8dcf6a48e5ed3b987e447d0006d5fa0b5cd34",
    "markets": "4c5c2fc55ebb24c17b2fd0e6909ed6f4cd83c0c2086bb993ada0f8345a9828c4",
    "shout": "d8da0c6b93e1159f2bb167afd8edfa9afb8b7847f0143b56720503417e73ba41",
    "outperformance": "042fd774363dd8283dc825c7f8df935ef72f2a09197b43bb899ec9af380fa542",
    "syscall": "664eac4992d1a9c75f74589a6c8d1d86283af89b49c680cdf37f26a209759b56",
    "division": "dcc37af6e84ff9d9fb1742a6610fe25a4cd0df363268849cde3846f508cca8e0",
    "multiplication": "19a6032204c2de4ebf0bab88317527ccdfcad3e479a1f13fa238dfd18cbee1b7",
    "integer": "c10e073ee77037bc813ea04cd96ae0f12ce0482c207a3452a994a1f514ab466d",
    "comparison": "262c400bd115faac66ce53ae1bd44218881067beff0aeec1d7a864860b714e1e",
    "registers": "5e3a7f27b2fc5f6a09a21ecd05410c58d978191d9c0f9e842c7bdef262232843",
    "transfer_conversion": "ea49416ea40ab9928c08fc1e7b5ce41b529bdb2e9f1c3ec95d6fe8549fee7c59",
    "dispatch": "27a9fe2a3f69f907e9534701aa2978f4fe8826c35ba215e548aa60ed30bc647b",
}


class Sources(NamedTuple):
    lean: str
    vm: str
    numeric: str
    router: str
    markets: str
    outperformance: str
    shout: str
    bigint: str
    abi: str
    gas: str
    syscalls: str
    host: str
    context: str


def single(source: str, pattern: str) -> str:
    hits = re.findall(pattern, source, flags=re.MULTILINE | re.DOTALL)
    if len(hits) != 1:
        raise ValueError(f"expected one numeric definition matching {pattern}")
    return hits[0]


def functions(source: str, names: str, *, methods: bool = False) -> list[str]:
    indent = "    " if methods else ""
    return [single(source, rf"^{indent}(?:pub(?:\(crate\))? )?fn {name}[<(].*?^{indent}\}}$")
            for name in names.split()]


def reviewed(s: Sources) -> dict[str, str]:
    """Pin arithmetic and numeric dispatch. Assume faithful lowering, TLV I/O and sufficient gas."""
    numeric, vm = s.numeric, s.vm
    execute = single(vm, r"^pub fn execute\(number: u32, vm: &mut IVM\)[^\n]+\{\n    match number \{.*?^\}$")
    definitions = [
        single(numeric, rf"^pub const {name}: [^\n]+;$")
        for name in ("MAX_MANTISSA_BITS", "MAX_DECIMAL_SCALE")
    ]
    for name in ("try_decimal_div_exact_observed", "validate_decimal_observed",
                 "validate_decimal_parts_observed", "decimal_division_operands_observed",
                 "classify_exact_division_inner", "classify_exact_rational_observed",
                 "classification_division", "exact_division_at_scale_observed",
                 "quotient_remainder", "scale_unbounded_observed",
                 "canonical_decimal_from_unbounded_observed", "finalize_bigint_observed"):
        indent = "    " if name in ("try_decimal_div_exact_observed", "validate_decimal_observed") else ""
        definitions.append(single(numeric, rf"^{indent}(?:pub )?fn {name}[<(].*?^{indent}\}}$"))
    return {
        "markets": single(s.markets, r"^namespace Projection$.*?^end Projection$"),
        "projection": single(s.lean, r"^namespace Projection$.*?^end Projection$"),
        "shout": single(s.shout, r"^namespace Projection$.*?^end Projection$"),
        "outperformance": single(s.outperformance, r"^namespace Projection$.*?^end Projection$"),
        "syscall": single(vm, r"^fn decimal_exact_division_observed\(.*?^\}$") + "\n" +
                   single(execute, r"^        syscalls::SYSCALL_DECIMAL_DIV_EXACT => \{.*?^        \}$"),
        "division": "\n".join(definitions),
        # The fused path scales the unbounded product, rounds once and calls
        # the same canonicalizer and finalizer already reviewed for division.
        "multiplication": "\n".join([
            single(numeric, r"^pub const MAX_MANTISSA_BYTES: [^\n]+;$"),
            *functions(numeric, "new try_new try_new_raw trim_trailing_zeros "
                       "try_decimal_mul try_decimal_mul_observed try_decimal_mul_div_round "
                       "try_decimal_mul_div_round_observed from_canonical_numeric as_numeric "
                       "into_numeric try_mul_decimal try_mul_div_decimal_round", methods=True),
            *functions(numeric, "mantissa_fits_numeric_domain decimal_product_division_operands_observed "
                       "rounded_quotient decimal_power_unbounded"),
        ]),
        "integer": "\n".join([
            single(s.bigint, r"^pub const MAX_BITS: [^\n]+;$"),
            single(s.bigint, r"^pub const MAX_ENCODED_BYTES: [^\n]+;$"),
            *functions(s.bigint, "inner from_inner twos_byte_len checked_mul checked_sub", methods=True),
            *functions(s.bigint, "signed_twos_byte_len"),
            *functions(vm, "enforce_int_domain checked_int_result"),
        ]),
        "comparison": "\n".join([
            single(s.bigint, r"^impl Ord for BigInt \{.*?^\}$"),
            single(numeric, r"^const QUANTITY_SUM_RELATION_LIMBS: [^\n]+;$"),
            single(numeric, r"^impl Ord for Quantity \{.*?^\}$"),
            *functions(numeric, "cmp_mul_u64", methods=True),
            *functions(numeric, "aligned_quantity_sum_limbs"),
            *functions(vm, "comparison"),
        ]),
        "registers": "\n".join([
            *(single(s.abi, rf"^pub const NUMERIC_{name}: [^\n]+;$") for name in
              ("RESULT_REGISTER", "STATUS_REGISTER", "FAILURE_MODE_REGISTER", "FAILURE_TRAP", "FAILURE_STATUS")),
            *functions(s.bigint, "try_to_u64", methods=True),
            *functions(vm, "failure_mode require_zero_registers decode_int_register "
                       "decode_decimal_register decode_quantity_register publish_int "
                       "publish_quantity publish_decimal publish_bool"),
        ]),
        "transfer_conversion": "\n".join([
            *(single(s.syscalls, rf"^pub const SYSCALL_{name}: [^\n]+;$") for name in
              ("INT_GT", "QUANTITY_GT", "QUANTITY_FROM_INT")),
            *functions(vm, "numeric_fault recover"),
            single(execute, r"^        syscalls::SYSCALL_QUANTITY_FROM_INT => \{.*?^        \}$"),
        ]),
        "dispatch": "\n".join([
            single(s.host, r"^        if crate::syscalls::is_numeric_v1_syscall\(number\) \{.*?^        \}$"),
            single(s.context, r"^    fn execute_numeric\([^\n]+ \{\n.*?^    \}$"),
            single(s.syscalls, r"^pub const fn is_numeric_v1_syscall\(.*?^\}$"),
            *(single(s.syscalls, rf"^pub const SYSCALL_{name}: [^\n]+;$") for name in
              ("INT_SUB", "INT_MUL", "INT_GE", "INT_LT", "DECIMAL_FROM_INT", "DECIMAL_DIV_EXACT",
               "DECIMAL_MUL", "QUANTITY_LT", "QUANTITY_MUL_DECIMAL", "QUANTITY_MUL_DIV_ROUND")),
            single(s.abi, r"^pub enum RoundingModeV1 \{.*?^\}$"),
            single(s.abi, r"^impl RoundingModeV1 \{.*?^\}$"),
            single(s.gas, r"^pub const MAX_DECIMAL_SCALE: [^\n]+;$"),
            *functions(vm, "rounding_mode_at resolve_failure resolve_bigint_failure resolve_observed"),
            # Grouped arms start with ADD for SUB and quantity/decimal MUL,
            # and EQ for all comparison operators.
            *(single(execute, rf"^        syscalls::SYSCALL_{name}\b.*?^        \}}$") for name in
              ("INT_ADD", "INT_MUL", "INT_EQ", "DECIMAL_FROM_INT", "DECIMAL_ADD",
               "QUANTITY_EQ", "QUANTITY_ADD", "DECIMAL_MUL_DIV_ROUND")),
        ]),
    }


def check(*inputs: str) -> None:
    src = Sources(*inputs)
    # check_bin_price covers both bin factors. check_swap_arithmetic covers
    # the pool's multiplier and fee bounds. Include the router's fee here.
    tokens = permission_tokens(src.router)
    for function in (
        """fn assert_valid_fee(int _ fee_pips) {
            require(fee_pips >= 0, DlmmRouterError::InvalidFeePips);
            require(fee_pips < 1_000_000, DlmmRouterError::InvalidFeePips);
        }""",
        """fn fee_multiplier(int _ fee_pips) -> decimal {
            assert_valid_fee(fee_pips);
            let decimal scale = 1_000_000;
            return (scale - decimal::from_int(fee_pips)) / scale;
        }""",
    ):
        expected = permission_tokens(function)
        hits = [i for i in range(len(tokens)) if tokens[i:i+2] == expected[:2]]
        if len(hits) != 1 or tokens[hits[0]:hits[0]+len(expected)] != expected:
            raise ValueError(f"review router {expected[1]} against ExactPips")
    for name, body in reviewed(src).items():
        if sha256(body.encode()).hexdigest() != REVIEWED[name]:
            raise ValueError(f"review {name} against exact rate and option payout proofs")


def sources(iroha: Path) -> Sources:
    vm = iroha / "crates/ivm/src"
    abi = iroha / "crates/ivm_abi/src"
    primitives = iroha / "crates/iroha_primitives/src"
    return Sources(
        (ROOT / "formal/SoraSwap/ExactPips.lean").read_text(),
        (vm / "numeric_v1.rs").read_text(),
        (primitives / "numeric.rs").read_text(),
        (ROOT / "contracts/dlmm/dlmm_router.ko").read_text(),
        (ROOT / "formal/SoraSwap/MarketRatios.lean").read_text(),
        (ROOT / "formal/SoraSwap/Outperformance.lean").read_text(),
        (ROOT / "formal/SoraSwap/ShoutPayout.lean").read_text(),
        (primitives / "bigint.rs").read_text(),
        (abi / "numeric.rs").read_text(),
        (vm / "numeric_gas.rs").read_text(),
        (abi / "syscalls.rs").read_text(),
        (vm / "host.rs").read_text(),
        (vm / "host/syscall_context.rs").read_text(),
    )


def probe(iroha: Path, primitives: Path) -> None:
    """Run exhaustive pips and sampled payouts with an already built Iroha dependency."""
    with tempfile.TemporaryDirectory() as folder:
        exe = Path(folder) / "exact_pips"
        subprocess.run(["rustc", "--edition=2024", "-O", "-L", f"dependency={primitives.parent}",
                        "--extern", f"iroha_primitives={primitives}", str(ROOT / "tests/exact_pips.rs"),
                        "-o", str(exe)], cwd=iroha, check=True)
        subprocess.run([str(exe)], check=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("iroha", type=Path)
    parser.add_argument("--primitives", type=Path, help="path to the selected libiroha_primitives rlib")
    args = parser.parse_args()
    check(*sources(args.iroha))
    print("Checked DLMM, auction and options ratio and payout projections against IVM arithmetic")
    if args.primitives:
        probe(args.iroha, args.primitives.resolve(strict=True))
