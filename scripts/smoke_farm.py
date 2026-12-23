"""Reconcile a smoke claim and unstake using the farm's committed reward indexes."""

from decimal import Decimal
import sys
from types import SimpleNamespace

from normalize_contract_view_response import canonical_numeric_text, parse_exact_json
from smoke_amounts import farm_rewards


def validate_evidence(report):
    views = report["view_results"]
    inputs = views["farm_forecast_inputs"]
    fields = ("stake", "total_stake", "stake_debt", "budget", "rate",
              "index_remainder", "distributed", "unstake")
    args = SimpleNamespace(**{
        name: Decimal(canonical_numeric_text(inputs[name], "Quantity", name))
        for name in fields
    })
    for name in ("reward_scale", "stake_index", "fund_index", "claim_elapsed", "unstake_elapsed"):
        setattr(args, name, int(canonical_numeric_text(inputs[name], "Int", name)))
    if (not 0 <= args.reward_scale <= 28 or not 0 < args.unstake <= args.stake
            or min(args.claim_elapsed, args.unstake_elapsed) <= 0
            or args.claim_elapsed + args.unstake_elapsed > 2**64 - 1
            or min(args.rate, args.budget) <= 0):
        raise ValueError("invalid farm stake, index or elapsed slots")

    claim, stake, accrued, total, budget, distributed = farm_rewards(args)
    mirror = views["farms_mirror_position"]
    expected = report["expectations"]
    amounts = [expected["expected_farm_" + k] for k in ("stake", "accrued", "claim")]
    if (not isinstance(mirror, list) or len(mirror) != 8 or type(mirror[0]) is not int
            or any(type(n) not in (int, Decimal) for n in mirror[1:] + amounts)
            or claim <= 0 or amounts != [stake, accrued, claim]
            or mirror != [1, stake, accrued, claim, total, budget, distributed, args.rate]):
        raise ValueError("farm claims and balances do not match the reward forecast")


if __name__ == "__main__":
    try:
        validate_evidence(parse_exact_json(sys.stdin.read(), parse_float=Decimal))
    except (KeyError, TypeError, ValueError, ArithmeticError, RecursionError) as error:
        sys.exit(f"invalid farm smoke: {error}")
