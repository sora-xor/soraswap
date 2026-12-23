"""Predict the cover manager's reserve and oracle observations with exact numbers."""

import argparse
import json
import sys
from decimal import Decimal, getcontext

from normalize_contract_view_response import canonical_numeric_text, parse_exact_json

getcontext().prec = 400
MAX_HEIGHT = 2**64 - 1


def quantity(value):
    return Decimal(canonical_numeric_text(value, "Quantity", "cover"))


def integer(value):
    return int(canonical_numeric_text(value, "Int", "cover"))


def text(value):
    return canonical_numeric_text(format(value.normalize(), "f"), "Quantity", "cover amount")


def reserves(before, payout, premium):
    balance, reserved, surplus, collected, settled = before
    if balance < reserved or surplus != balance - reserved:
        raise ValueError("cover reserve is underfunded or inconsistent")
    topup = max(Decimal(0), payout - premium - surplus)
    funded = balance + topup
    locked = [funded + premium, reserved + payout, surplus + topup + premium - payout,
              collected + premium, settled]
    after = [locked[0] - payout, reserved, locked[2], locked[3], settled + payout]
    return topup, locked, after


def plan(args):
    policy = parse_exact_json(args.policy)
    lower, upper, payout, premium, notional = (quantity(policy[key]) for key in
        ("lower_bound", "upper_bound", "payout_amount", "premium_paid", "covered_notional"))
    term, duration, required = (integer(policy[key]) for key in
        ("term_slots", "breach_duration_slots", "required_observations"))
    arm, trigger = map(quantity, args.prices)
    stale, lag, attempts = map(integer, args.window)
    if not lower < upper or not lower <= arm <= upper or lower <= trigger <= upper:
        raise ValueError("cover requires an in-range arm price and an out-of-range breach")
    if min(payout, premium, notional) <= 0 or term < 2 or not 1 <= duration <= term:
        raise ValueError("invalid cover quantities, term or breach duration")
    # The runner signs a separate transaction after sampling the height.
    if lag < 0 or stale <= lag or stale > MAX_HEIGHT or term > MAX_HEIGHT:
        raise ValueError("the oracle stale window must allow for lag and the next commit")
    if required != 3 or attempts < required or duration > (attempts - 1) * stale:
        raise ValueError("cover needs three observations and enough attempts for the breach duration")
    terms = parse_exact_json(args.terms)
    configured, rate, shortest, longest, minimum, observations, width = map(integer, [*terms[:6], terms[7]])
    if (len(terms) != 8 or configured != 1 or not shortest <= term <= longest or duration < minimum
            or required < observations or payout < quantity(terms[6])
            or premium * 10000 < payout * rate or (upper - lower) * 10000 < upper * width):
        raise ValueError("cover policy does not meet the manager's product terms")
    # The contract also materializes the products before comparing them.
    for value in (premium * 10000, payout * rate, (upper - lower) * 10000, upper * width):
        text(value)
    before = list(map(quantity, parse_exact_json(args.reserve)))
    topup, locked, after = reserves(before, payout, premium)
    if not 0 <= args.scale <= 28 or any(v.as_tuple().exponent < -args.scale for v in (payout, premium, topup)):
        raise ValueError("cover payout, premium and top-up must fit the settlement asset precision")
    funded = [before[0] + topup, before[1], before[2] + topup, *before[3:]]
    # The first target includes the lag. Later targets follow the previously
    # sampled height by at most one breach interval. Allow a slow final commit.
    wait_attempts = max(180, 60 + max(lag + 1, min(stale, duration)))
    if wait_attempts > sys.maxsize:
        raise ValueError("cover wait exceeds the shell's attempt counter")
    print(json.dumps({"topup": text(topup), "spend": text(topup + premium), "wait_attempts": wait_attempts,
                      "funded": list(map(text, funded)),
                      "locked": list(map(text, locked)), "after": list(map(text, after))}))


def observations(registration, term, duration, stale, slots):
    """Replay the contract's consecutive breach rule, including stale restarts."""
    if not 0 < registration <= MAX_HEIGHT or not 1 <= duration <= term <= MAX_HEIGHT or not 1 <= stale <= MAX_HEIGHT:
        raise ValueError("invalid cover schedule")
    previous = registration
    count = start = elapsed = 0
    claimable = False
    for index, slot in enumerate(slots):
        if claimable or not previous < slot <= MAX_HEIGHT:
            raise ValueError("cover observations must advance and stop when claimable")
        if index:  # The first observation arms the policy.
            if not count or slot - previous > stale:
                if slot > registration + term:
                    raise ValueError("cannot start or restart the breach after the term")
                start, count = slot, 1
            else:
                count += 1
            elapsed = slot - start
            claimable = count >= 3 and elapsed >= duration
        previous = slot
    return start, count, elapsed, claimable


def progress(args):
    registration, term, duration, stale, attempts = args.schedule
    start, count, elapsed, claimable = observations(registration, term, duration, stale, args.slots)
    remaining = max(0, duration - elapsed)
    budget = attempts - (len(args.slots) - 1)
    # Divide the remaining duration over the necessary intervals. Waiting
    # the entire duration after the first breach can reset the count to one.
    # If the budget allows it, leave one block for the height to advance
    # between the successful wait and the subsequent oracle sample.
    gap = stale - 1 if stale > 1 and remaining <= budget * (stale - 1) else stale
    intervals = max(3 - count, (remaining + gap - 1) // gap)
    if intervals > budget:
        raise ValueError("too few remaining cover attempts to reach a claim")
    if claimable:
        due = 0
    elif not count:
        due = args.slots[-1] + 1
        if due > registration + term:
            raise ValueError("no term left for the first breach")
    else:
        due = args.slots[-1] + max(1, (remaining + intervals - 1) // intervals)
    print(start, count, elapsed, 2 if claimable else 1, due)


def report_quantity(value):
    if type(value) not in (int, Decimal):
        raise ValueError("cover report amounts must be numbers")
    number = Decimal(value)
    if number.adjusted() > 153 or number.as_tuple().exponent < -28:
        raise ValueError("cover report amount exceeds contract precision")
    return quantity(format(number, "f"))


def evidence(report):
    views, expected, tx = report["view_results"], report["expectations"], report["tx_hashes"]
    policy, schedule = views["cover_policy_state"], views["cover_schedule"]
    slots = schedule["oracle_slots"]
    registration, term, stale = (schedule[key] for key in ("registration", "term", "stale"))
    manager = views["cover_manager_config"]
    if (not isinstance(manager, list) or len(manager) != 9
            or not all(isinstance(value, str) and value.strip() for value in manager[:3])
            or manager[1] == manager[2] or not all(type(n) is int for n in manager[3:])
            or manager[3] != 0 or manager[4] < 1 or manager[5:] != [301, 3, 10, stale]):
        raise ValueError("cover manager does not match the active observation schedule")
    if (not isinstance(policy, list) or len(policy) != 12 or not isinstance(slots, list)
            or not all(isinstance(views[key], list) for key in ("cover_reserve_before", "cover_reserve"))
            or not isinstance(expected["expected_cover_reserve"], list) or not isinstance(tx, dict)
            or not all(type(n) is int for n in [registration, term, stale, *slots, policy[4], policy[5],
                                                policy[8], policy[9], policy[10]])):
        raise ValueError("invalid cover evidence shape")
    values = list(map(report_quantity, policy))
    _, count, elapsed, claimable = observations(registration, term, policy[4], stale, slots)
    payout, premium = values[3], values[7]
    if (not claimable or policy[0] != 1 or values[1] >= values[2] or min(values[6], payout, premium) <= 0
            or policy[5] != 3 or policy[8:11] != [3, elapsed, count] or values[11] != payout
            or report_quantity(expected["expected_cover_claim_payout"]) != payout):
        raise ValueError("cover observations or claim do not match the policy")
    before = list(map(report_quantity, views["cover_reserve_before"]))
    topup, _, after = reserves(before, payout, premium)
    if (list(map(report_quantity, views["cover_reserve"])) != after
            or list(map(report_quantity, expected["expected_cover_reserve"])) != after):
        raise ValueError("cover reserve does not reflect the settled claim")
    steps = ["cover_register_policy", "cover_arm", "cover_route_claim"]
    if topup:
        steps.append("cover_fund_reserve")
    elif tx.get("cover_fund_reserve") is not None:
        raise ValueError("unexpected cover reserve deposit")
    triggers = [f"cover_trigger_{i}" for i in range(1, len(slots))]
    fields = {key for key in tx if key.startswith("cover_trigger_")}
    if fields != set(triggers) | {"cover_trigger_4"} or (len(triggers) == 3 and tx["cover_trigger_4"] is not None):
        raise ValueError("cover transaction count differs from observation count")
    hashes = [v.lower() for v in tx.values() if isinstance(v, str)]
    for step in steps + triggers:
        value = tx[step]
        if (not isinstance(value, str) or len(value) != 64 or value == "0" * 64
                or any(c not in "0123456789abcdefABCDEF" for c in value) or hashes.count(value.lower()) != 1):
            raise ValueError(f"missing or repeated transaction for {step}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    commands = parser.add_subparsers(dest="command", required=True)
    prepare = commands.add_parser("plan")
    for name in ("policy", "terms", "reserve"):
        prepare.add_argument("--" + name, required=True)
    prepare.add_argument("--prices", nargs=2, required=True)
    prepare.add_argument("--scale", type=int, required=True)
    prepare.add_argument("--window", nargs=3, required=True)
    observe = commands.add_parser("progress")
    observe.add_argument("--schedule", type=int, nargs=5, required=True)
    observe.add_argument("--slots", type=int, nargs="+", required=True)
    commands.add_parser("evidence")
    args = parser.parse_args()
    try:
        if args.command == "plan":
            plan(args)
        elif args.command == "progress":
            progress(args)
        else:
            evidence(parse_exact_json(sys.stdin.read(), parse_float=Decimal))
    except (ArithmeticError, IndexError, ValueError, TypeError, KeyError) as error:
        sys.exit(f"invalid cover smoke: {error}")


if __name__ == "__main__":
    main()
