"""Check perps position IDs, margin adjustments, liquidation passes and settlement."""

from collections import Counter
from decimal import Decimal
import re
import sys

from normalize_contract_view_response import (
    MAX_NEGATIVE_MAGNITUDE, MAX_POSITIVE_MANTISSA, canonical_numeric_text, parse_exact_json,
)


PASSES = {
    "queue": [1, 0, 1, 1, 1, 0, 0],
    "recovery": [1, 0, 0, 1, 0, 1, 0],
    "requeue": [1, 0, 1, 1, 1, 0, 0],
    "execute": [0, 0, 0, 1, 0, 0, 1],
}


def integers(values, size):
    if (not isinstance(values, list) or len(values) != size
            or not all(type(n) is int and -MAX_NEGATIVE_MAGNITUDE <= n <= MAX_POSITIVE_MANTISSA for n in values)):
        raise ValueError(f"expected {size} contract integers")
    return values


def position_ids(value):
    # Kotodama counters can exceed the machine word used by shell arithmetic.
    first = int(canonical_numeric_text(value, "Int", "next position ID"))
    if not 1 <= first <= MAX_POSITIVE_MANTISSA - 2:
        raise ValueError("engine cannot allocate two positive position IDs")
    return first, first + 1, first + 2


def balances(values):
    initial, added, removed, held, final = (int(canonical_numeric_text(v, "Int", "perps balance")) for v in values)
    if min(initial, added, removed) <= 0 or initial + added <= removed or not 0 <= held <= final:
        raise ValueError("invalid margin adjustments or funding balance")
    return integers([initial + added, initial + added - removed, final - held], 3)


def validate_evidence(report, public):
    views, expected, hashes = report["view_results"], report["expectations"], report["tx_hashes"]
    steps = []
    for step, state in PASSES.items():
        if integers(views[f"perps_liquidation_{step}_state"], 7) != state:
            raise ValueError(f"incorrect liquidation {step} counters")
        steps.extend((f"perps_liquidation_{step}_pass", f"perps_publish_liquidation_{step}_oracle"))
    # The final market view can reflect a subsequent empty native scan.
    if integers(views["perps_liquidation_state"], 7) not in (PASSES["execute"], [0] * 7):
        raise ValueError("the market still has active or queued positions")
    if public:
        steps.extend(("perps_pause_trigger_lifecycle", "perps_restore_trigger_lifecycle"))
        before = integers(views["perps_lifecycle_before"], 3)
        paused = integers(views["perps_lifecycle_paused"], 3)
        final = integers(views["perps_lifecycle"], 7)
        active = report["trigger_evidence"]["active_trigger_ids"]
        if (before[0] != 1 or before[1] < 0 or not 1 <= before[2] <= 4
                or paused != [0, *before[1:]] or final[:3] != before or min(final[3:]) < 0
                or not isinstance(active, list) or "soraswap_perps_lifecycle_tick" not in active):
            raise ValueError("perps lifecycle was not paused and restored")
    counts = Counter(value.lower() for value in hashes.values() if isinstance(value, str))
    for step in steps:
        value = hashes[step]
        if (not isinstance(value, str) or not re.fullmatch("[a-fA-F0-9]{64}", value)
                or value == "0" * 64 or counts[value.lower()] != 1):
            raise ValueError(f"missing or repeated transaction for {step}")

    recovered = integers(views["perps_recovery_position_state"], 11)
    closed = integers(views["perps_liquidation_position_state"], 11)
    if (recovered[:3] != [1, 1, 1] or recovered[3] == 0 or recovered[4] <= 0 or recovered[5:7] != [0, 0]
            or recovered[10] or recovered[7] <= 0 or recovered[8] != recovered[9] or recovered[8] <= 0
            or integers(views["perps_recovery_position_liquidation_state"], 3) != [0, 0, 0]
            or closed[:6] != [1, 4, 1, 0, 0, 0] or closed[7] != recovered[7] or closed[10]
            or closed[8] != closed[9] or closed[8] <= 0 or (recovered[8] - closed[8]) * recovered[3] <= 0):
        raise ValueError("position did not recover and then liquidate")
    market = integers(views["perps_market_state"], 13)
    leverage, maintenance, fee = market[4:7]
    if (market[:3] != [1, 1, 0] or market[10:12] != [0, 0] or leverage <= 10_000
            or not 0 < fee <= maintenance or leverage * maintenance >= 100_000_000):
        raise ValueError("invalid liquidation market or margin terms")

    def healthy(mark):
        notional = (abs(recovered[3]) * mark + 9_999) // 10_000
        required = (notional * maintenance + 9_999) // 10_000
        return recovered[4] + recovered[3] * (mark - recovered[7]) // 10_000 >= required

    if not healthy(recovered[8]) or healthy(closed[8]):
        raise ValueError("position health does not match the recovery and liquidation marks")
    queued, reward, residual = integers(views["perps_liquidation_position_liquidation_state"], 3)
    payout = reward + residual
    terms = integers([expected["expected_perps_liquidation_" + key] for key in
                      ("keeper_reward", "owner_residual", "payout", "realized_pnl")], 4)
    # No funding accrues at equal mark and index prices. The losing trade leaves
    # a positive owner residual, so neither the keeper fee nor the pool cap clips the loss.
    loss = recovered[3] * (closed[8] - recovered[7]) // 10_000
    if (queued or min(reward, residual) <= 0 or reward != recovered[4] * fee // 10_000
            or loss >= 0 or closed[6] != loss or closed[6] != payout - recovered[4]
            or terms != [reward, residual, payout, closed[6]]):
        raise ValueError("keeper and owner payments do not reconcile with the position")
    oracle = integers(views["perps_market_oracle"], 5)
    if oracle[:3] != [closed[8], closed[9], 25] or oracle[3] <= 0 or oracle[4] != 174:
        raise ValueError("final oracle does not match the liquidation pass")

    # The first close can pay a profit only from general surplus. Its
    # loss is capped at the margin remaining after the withdrawal.
    funded = integers(views["perps_position_after_add"], 11)
    reduced = integers(views["perps_position_after_remove"], 11)
    removed, realized, paid = integers([expected["expected_perps_" + key] for key in
                                        ("remove_payout", "realized_pnl", "close_payout")], 3)
    remaining = reduced[4]
    at_entry = [1, 1, 1, recovered[3], remaining, 0, 0, *([recovered[7]] * 3), 0]
    if (reduced != at_entry or funded != [*at_entry[:4], remaining + removed, *at_entry[5:]]
            or removed <= 0 or remaining <= 0):
        raise ValueError("unexpected position margin after deposit or withdrawal")
    trade = integers(views["perps_position_state"], 11)
    held, general = integers(views["perps_funding_balance_before"], 2)
    quoted = recovered[3] * (trade[8] - trade[7]) // 10_000
    if (trade[:7] != [1, 2, 1, 0, 0, 0, realized] or trade[7] != recovered[7]
            or trade[8] <= 0 or trade[8] != trade[9] or trade[10] or paid != remaining + realized
            or realized != max(-remaining, min(quoted, general))):
        raise ValueError("first position did not close at the recorded payout")
    pool = views["perps_collateral_pool"]
    if not isinstance(pool, list) or not pool or not isinstance(pool[0], str) or not pool[0].strip():
        raise ValueError("missing perps custody account")
    balance, margin, surplus = integers(pool[1:], 3)
    before = views["perps_collateral_pool_before"]
    if not isinstance(before, list) or not before or before[0] != pool[0]:
        raise ValueError("perps custody changed during smoke")
    initial, reserved, available = integers(before[1:], 3)
    final_held, final_general = integers(views["perps_funding_balance"], 2)
    if (reserved or initial != available or min(held, general, final_general) < 0 or held != final_held
            or initial != held + general or final_held + final_general != balance
            or initial - realized - loss != balance):
        raise ValueError("perps pool balance does not reconcile with the two trades")
    predicted = expected["expected_perps_collateral_pool"]
    if margin or balance != surplus or balance < 0 or pool != predicted or not all(type(n) is int for n in predicted[1:]):
        raise ValueError("collateral pool does not match the expected free balance")


if __name__ == "__main__":
    try:
        if len(sys.argv) == 3 and sys.argv[1] == "positions":
            print(*position_ids(sys.argv[2]))
        elif len(sys.argv) == 7 and sys.argv[1] == "balances":
            print(*balances(sys.argv[2:]))
        elif sys.argv[1:] in (["local"], ["public"]):
            validate_evidence(parse_exact_json(sys.stdin.read(), parse_float=Decimal), sys.argv[1] == "public")
        else:
            raise ValueError("expected local, public, positions <next ID> or balances <initial> <add> <remove> <held> <final>")
    except (AttributeError, KeyError, TypeError, ValueError, RecursionError) as error:
        sys.exit(f"invalid perps smoke: {error}")
