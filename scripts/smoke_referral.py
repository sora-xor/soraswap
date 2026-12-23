"""Verify both referral claims against the reported XOR accrual and scale."""

from decimal import Decimal
import sys
from types import SimpleNamespace

from normalize_contract_view_response import canonical_numeric_text, parse_exact_json
from smoke_amounts import referral_amounts


def amount(value):
    if type(value) not in (int, Decimal):
        raise ValueError("expected a numeric referral amount")
    number = Decimal(value)
    if number.adjusted() > 153 or number.as_tuple().exponent < -28:
        raise ValueError("referral amount exceeds contract precision")
    return canonical_numeric_text(format(number, "f"), "Quantity", "referral amount")


def validate_evidence(report):
    mirror = report["view_results"]["referral_mirror_member"]
    expected = report["expectations"]
    scale = expected["expected_referral_asset_scale"]
    if (not isinstance(mirror, list) or len(mirror) != 13 or type(scale) is not int
            or not all(type(mirror[i]) is int for i in (0, 2, 3, 7, 8, 12))):
        raise ValueError("invalid referral mirror or reward scale")
    for index in (1, 4, 5, 6, 9, 10, 11):
        amount(mirror[index])
    threshold, direct, parent = mirror[1:4]
    child_reward, parent_reward = referral_amounts(SimpleNamespace(
        amount=amount(expected["expected_referral_accrual"]), scale=scale,
        claim_threshold=amount(threshold), direct_bps=str(direct), parent_bps=str(parent),
    ))
    if (Decimal(amount(expected["expected_referral_member_total"])) != child_reward
            or Decimal(amount(expected["expected_referral_parent_total"])) != parent_reward
            or mirror != [1, threshold, direct, parent, 0, child_reward, child_reward, 1,
                          1, 0, parent_reward, parent_reward, 1]):
        raise ValueError("expected both member rewards to be credited and claimed exactly once")

    hashes = report["tx_hashes"]
    submitted = [value.lower() for value in hashes.values() if isinstance(value, str)]
    for step in ("referral_bind_parent", "referral_bind", "referral_accrue", "referral_claim", "referral_parent_claim"):
        tx = hashes[step]
        if (not isinstance(tx, str) or len(tx) != 64 or tx == "0" * 64
                or any(c not in "0123456789abcdefABCDEF" for c in tx) or submitted.count(tx.lower()) != 1):
            raise ValueError(f"missing or repeated transaction for {step}")
    if any(hashes.get(field) is not None for field in ("referral_init_only_config", "referral_init_only_tiers")):
        raise ValueError("referral terms are immutable after initialization")


if __name__ == "__main__":
    try:
        validate_evidence(parse_exact_json(sys.stdin.read(), parse_float=Decimal))
    except (KeyError, TypeError, ValueError, ArithmeticError, AttributeError, RecursionError) as error:
        sys.exit(f"invalid referral smoke: {error}")
