"""Validate one-for-one launch vault deposits, redemption requests and claims."""

import argparse
from decimal import Decimal, localcontext
import json
import sys

from normalize_contract_view_response import MAX_POSITIVE_MANTISSA, canonical_numeric_text, parse_exact_json


def amounts(deposit, shares, scales):
    deposit = Decimal(canonical_numeric_text(deposit, "Quantity", "deposit"))
    shares = Decimal(canonical_numeric_text(shares, "Quantity", "redeem shares"))
    if not 0 < shares <= deposit:
        raise ValueError("redeem shares must be positive and no greater than the deposit")
    if not all(0 <= scale <= 28 for scale in scales) or any(
            -value.as_tuple().exponent > min(scales) for value in (deposit, shares)):
        raise ValueError("amount exceeds the underlying or share asset scale")
    return deposit, shares


def wire_amount(value, label):
    if type(value) not in (int, Decimal):
        raise ValueError(f"invalid {label}")
    value = Decimal(value)
    if not value.is_finite() or not 0 <= value <= MAX_POSITIVE_MANTISSA or value.as_tuple().exponent < -28:
        raise ValueError(f"invalid {label}")
    return canonical_numeric_text(format(value.normalize(), "f"), "Quantity", label)


def forecast(before, pending, deposit, shares):
    if (not isinstance(before, list) or len(before) != 5 or before[0] != "1"
            or int(canonical_numeric_text(before[1], "Int", "vault strategy")) < 0 or before[2] not in ("0", "1")):
        raise ValueError("the bootstrap launch vault must be registered with valid settings")
    assets = Decimal(canonical_numeric_text(before[3], "Quantity", "prior assets"))
    if before[3] != before[4]:
        raise ValueError("the vault must back outstanding shares one-for-one")
    pending = Decimal(canonical_numeric_text(pending, "Quantity", "pending assets"))
    funded = wire_amount(assets + deposit, "funded total")
    outstanding = wire_amount(assets + deposit - shares, "post-request total")
    return {
        "funded_state": before[:3] + [funded, funded],
        "requested_state": before[:3] + [outstanding, outstanding],
        "pending_requested": wire_amount(pending + shares, "requested pending assets"),
    }


def numeric_state_to_wire(state):
    if not isinstance(state, list) or len(state) != 5 or not all(type(n) is int for n in state[:3]):
        raise ValueError("expected a numeric vault state")
    return [str(n) for n in state[:3]] + [wire_amount(n, "vault total") for n in state[3:]]


def validate_evidence(report):
    views = report["view_results"]
    redemption = views["vault_redemption"]
    deposit, shares = amounts(redemption["deposit"], redemption["shares"], (28, 28))
    if deposit - shares != 15:
        raise ValueError("release smoke must leave 15 new vault shares outstanding")
    before = numeric_state_to_wire(views["vault_state_before"])
    plan = forecast(before, redemption["pending_before"], deposit, shares)
    if any(redemption[key] != value for key, value in plan.items()):
        raise ValueError("deposit, share burn or pending assets do not reconcile")
    # A native lifecycle tick may mark the request ready before the first read.
    claim_slot = int(canonical_numeric_text(redemption["claim_slot"], "Int", "claim slot"))
    if (not int(before[2]) < claim_slot < 2**64
            or redemption["request"] not in (["1", redemption["shares"], "1"], ["1", redemption["shares"], "3"])
            or redemption["claimed_request"] != ["1", redemption["shares"], "2"]):
        raise ValueError("invalid redemption request, claim slot or final status")
    if (numeric_state_to_wire(views["vault_state"]) != plan["requested_state"]
            or numeric_state_to_wire(report["expectations"]["expected_vault_state"]) != plan["requested_state"]
            or wire_amount(views["vault_pending_assets"], "final pending assets") != redemption["pending_before"]):
        raise ValueError("claim did not restore pending assets and preserve the vault totals")


def main():
    if sys.argv[1:] == ["evidence"]:
        try:
            validate_evidence(parse_exact_json(sys.stdin.read(), parse_float=Decimal))
        except (KeyError, TypeError, ValueError, ArithmeticError, RecursionError) as error:
            sys.exit(f"invalid vault smoke evidence: {error}")
        return

    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("deposit")
    parser.add_argument("shares")
    parser.add_argument("--scales", nargs=2, type=int, default=(28, 28))
    parser.add_argument("--before", type=json.loads)
    parser.add_argument("--pending-before")
    args = parser.parse_args()
    try:
        deposit, shares = amounts(args.deposit, args.shares, args.scales)
        if args.before is not None or args.pending_before is not None:
            print(json.dumps(forecast(args.before, args.pending_before, deposit, shares)))
    except (ValueError, ArithmeticError) as error:
        parser.error(f"invalid vault smoke configuration: {error}")


if __name__ == "__main__":
    with localcontext() as context:
        # Allow a 512-bit mantissa, 28 fractional places and a carry.
        context.prec = 200
        main()
