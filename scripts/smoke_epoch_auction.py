"""Verify the native close proof against the smoke report's final epoch view."""

from decimal import Decimal
import sys

from normalize_contract_view_response import MAX_POSITIVE_MANTISSA, canonical_numeric_text, parse_exact_json


TRIGGER = "soraswap_epoch_auction_close"
MAX_HEIGHT = 2**64 - 1
# 64 orders on a 64-tick grid at 256 order-price pairs per block.
MAX_CLOSE_ROUNDS = 65


def validate_state(state):
    if not isinstance(state, list) or len(state) != 11:
        raise ValueError("expected eleven epoch_state fields")
    if not all(type(n) is int and 0 <= n <= MAX_POSITIVE_MANTISSA for n in state[:9] + state[10:]):
        raise ValueError("invalid epoch integer")
    epoch, status, start, end, lower, upper, step, orders, tick, base, closed = state
    if not epoch or not start < end <= MAX_HEIGHT or orders > 64:
        raise ValueError("invalid epoch ID, interval or order count")
    if not 0 < lower <= upper or not step or (upper - lower) % step or (upper - lower) // step >= 64:
        raise ValueError("invalid auction tick grid")

    # The report carries a normalized JSON quantity, possibly in exponent form.
    if type(base) is Decimal:
        if not 0 <= base <= MAX_POSITIVE_MANTISSA or base.as_tuple().exponent < -28:
            raise ValueError("invalid clearing quantity")
        text = format(base, "f")
        canonical_numeric_text(text.rstrip("0").rstrip(".") if "." in text else text, "Quantity", "clearing base")
    elif type(base) is not int or not 0 <= base <= MAX_POSITIVE_MANTISSA:
        raise ValueError("invalid clearing quantity")
    if status == 1:
        if closed or tick or base:
            raise ValueError("active epoch already has a clearing result")
    elif status != 2 or not end <= closed <= MAX_HEIGHT:
        raise ValueError("invalid epoch status or close height")
    if base:
        if orders < 2 or not lower <= tick <= upper or (tick - lower) % step:
            raise ValueError("a fill requires two orders and an aligned clearing tick")
    elif tick:
        raise ValueError("unmatched orders require a zero clearing tick")


def trigger_ids(values):
    if not isinstance(values, list) or not all(isinstance(t, str) and t for t in values):
        raise ValueError("invalid trigger ID list")
    return values


def validate_evidence(report):
    evidence = report["trigger_evidence"]
    proof = evidence["epoch_auction_native_close"]
    before, after = proof["before_state"], proof["after_state"]
    final = report["view_results"]["epoch_auction_state"]
    for state in (before, after, final):
        validate_state(state)
    if proof["ok"] is not True or after[1] != 2 or after != final:
        raise ValueError("close proof does not match the terminal epoch view")
    if before[0] != after[0] or before[2:7] != after[2:7] or (before[1] == 2 and before != after):
        raise ValueError("epoch identity, configuration or closed state changed")
    if type(proof["end_slot"]) is not int or proof["end_slot"] != after[3]:
        raise ValueError("close deadline differs from the epoch end")
    waited, rounds = proof["waited_for_due_slot"], proof["close_rounds"]
    if (waited is not (before[1] == 1) or type(rounds) is not int
            or not (1 <= rounds <= MAX_CLOSE_ROUNDS if waited else rounds == 0)):
        raise ValueError("invalid native close wait or block count")

    detail = proof["trigger"]
    if (TRIGGER not in trigger_ids(evidence["expected_trigger_ids"])
            or TRIGGER not in trigger_ids(evidence["registered_trigger_ids"])
            or evidence["missing_expected_trigger_ids"] != []
            or detail["id"] != TRIGGER or detail["registered"] is not True
            or detail["trigger"]["id"] != TRIGGER):
        raise ValueError("native close trigger registration is missing")
    # Public smoke samples the top-level active list before waiting for close.
    if TRIGGER in trigger_ids(proof["active_trigger_ids_after_close"]):
        raise ValueError("native close trigger remained active")


if __name__ == "__main__":
    try:
        validate_evidence(parse_exact_json(sys.stdin.read(), parse_float=Decimal))
    except (KeyError, TypeError, ValueError, ArithmeticError, RecursionError) as error:
        sys.exit(f"invalid epoch auction smoke: {error}")
