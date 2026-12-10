"""Native asset and LP share quantity expectations for bootstrap and transaction smoke evidence."""

import argparse
import json
import sys
from decimal import Decimal, ROUND_CEILING, ROUND_FLOOR, getcontext

getcontext().prec = 400
UNIT = Decimal("1e-28")
PPM = Decimal(1_000_000)


def floor28(value):
    return value.quantize(UNIT, rounding=ROUND_FLOOR)


def ceil28(value):
    return value.quantize(UNIT, rounding=ROUND_CEILING)


def bin_price(bin_id, step):
    if not 1 <= step <= 100_000 or abs(bin_id) > 200_000:
        raise ValueError("DLMM bin id or step out of range")
    n, power, acc = abs(bin_id), Decimal(1), (PPM + step) / PPM
    while n:
        if n & 1:
            power = floor28(power * acc)
            if power > 20000:
                raise ValueError("DLMM bin power exceeds 20000")
        n >>= 1
        if n:
            acc = floor28(acc * acc)
            if acc > 20000:
                raise ValueError("DLMM bin power exceeds 20000")
    return power if bin_id >= 0 else floor28(1 / power)


def asset_units(args):
    if not 0 <= args.base_scale <= 28 or not 0 <= args.quote_scale <= 28:
        raise ValueError("invalid asset scale")
    return tuple(Decimal(1).scaleb(-scale) for scale in (args.base_scale, args.quote_scale))


def deposit_amounts(price, reserves, supply, amounts, fee, units):
    if not 0 <= fee < PPM:
        raise ValueError("invalid fee pips")
    if any(a < 0 or a != a.quantize(u, rounding=ROUND_FLOOR) for a, u in zip(amounts, units)):
        raise ValueError("invalid deposit amount or asset precision")
    value = amounts[0] * price + amounts[1]
    total = reserves[0] * price + reserves[1]
    fees = [Decimal(0), Decimal(0)]
    if not supply:
        return floor28(value), fees
    minted = floor28(supply * value / total)
    claims = [((r + a) * minted / (supply + minted)).quantize(u, rounding=ROUND_FLOOR)
              for r, a, u in zip(reserves, amounts, units)]
    for i in range(2):
        if claims[1-i] > amounts[1-i]:
            implicit = amounts[i] - claims[i]
            fees[i] = min(amounts[i], (implicit * fee / (PPM - fee)).quantize(units[i], rounding=ROUND_CEILING))
    net_value = (amounts[0] - fees[0]) * price + amounts[1] - fees[1]
    return floor28(supply * net_value / total), fees


def seed_shares(args):
    price = bin_price(args.active, args.step)
    units = asset_units(args)
    initial, _ = deposit_amounts(price, (0, 0), 0, args.initial, args.fee, units)
    minted, fees = deposit_amounts(price, args.initial, initial, args.position, args.fee, units)
    if not initial or not minted:
        raise ValueError("active seeds must mint shares")
    if args.next[0] or args.far[1]:
        raise ValueError("the lower seed takes quote and the upper seed takes base")
    adjacent = [deposit_amounts(bin_price(args.active + offset, args.step), (0, 0), 0,
                                amounts, args.fee, units)[0]
                for offset, amounts in [(-1, args.next), (1, args.far)]]
    if not all(adjacent):
        raise ValueError("adjacent seeds must mint shares")
    reserves = [r + a - f for r, a, f in zip(args.initial, args.position, fees)]
    if args.cap and any(x > args.cap for pair in (args.initial, reserves, args.next, args.far) for x in pair):
        raise ValueError("seed reserve exceeds the bin cap")
    if minted < args.min_shares:
        raise ValueError("seed position mints fewer than its minimum shares")
    growth = [floor28(f / initial) for f in fees]
    return initial + minted, minted, *adjacent, *reserves, *growth, *fees


def route_topup(args):
    base, quote = args.reserves
    units = asset_units(args)
    if args.amount <= 0 or args.amount != args.amount.quantize(units[0], rounding=ROUND_FLOOR):
        raise ValueError("invalid swap input")
    if not 0 <= args.fee < PPM or args.cap and base + args.amount > args.cap:
        raise ValueError("invalid fee or insufficient input headroom")
    price = bin_price(args.active, args.step)
    output = (floor28(args.amount * (PPM - args.fee) / PPM) * price).quantize(units[1], rounding=ROUND_FLOOR)
    if output <= 0:
        raise ValueError("swap would return zero quote units")
    required = output + units[1]
    shortfall = (required + args.min_quote - quote).quantize(units[1], rounding=ROUND_CEILING)
    if shortfall <= 0:
        return required, 0

    # Bracket the target in whole atoms, accounting for the composition fee
    # on a quote-only top-up. The final candidate must also fit the reserve cap.
    def net(atoms):
        amount = atoms * units[1]
        minted, fees = deposit_amounts(price, args.reserves, args.supply, (Decimal(0), amount), args.fee, units)
        return amount - fees[1] if minted else Decimal(0)
    lo, hi = 0, int(shortfall / units[1])
    while net(hi) < shortfall:
        lo, hi = hi, 2 * hi
    while hi > lo + 1:
        mid = (lo + hi) // 2
        if net(mid) < shortfall:
            lo = mid
        else:
            hi = mid
    if args.cap and quote + net(hi) > args.cap:
        raise ValueError("active bin quote reserve would exceed the liquidity cap")
    return required, hi * units[1]


def route_swap(args):
    bins = json.load(sys.stdin, parse_float=Decimal, parse_int=Decimal)
    indexed = sorted(((int(row["bin_id"]), *map(Decimal, row["result"][:3])) for row in bins
                      if int(row["bin_id"]) <= args.active), reverse=True)
    start_price = bin_price(args.active, args.step)
    base_unit, quote_unit = units = asset_units(args)
    if (not 0 <= args.fee < PPM or args.amount <= 0
            or args.amount.quantize(base_unit, rounding=ROUND_FLOOR) != args.amount):
        raise ValueError("invalid fee or swap input")
    remaining, received = args.amount, Decimal(0)
    multiplier = (PPM - args.fee) / PPM
    for bin_id, base, quote, supply in indexed[:args.max_bins]:
        price = bin_price(bin_id, args.step)
        impact = ((abs(price - start_price) / start_price)
                  .quantize(Decimal("1e-12"), rounding=ROUND_CEILING) * 10000)
        if args.impact_cap and impact.to_integral_value(rounding=ROUND_CEILING) > args.impact_cap:
            break
        available = max(Decimal(0), quote - args.min_quote).quantize(quote_unit, rounding=ROUND_FLOOR)
        if not available:
            continue
        gross = min(remaining, max(Decimal(0), args.cap - base)) if args.cap else remaining
        gross = gross.quantize(base_unit, rounding=ROUND_FLOOR)
        out = (floor28(gross * multiplier) * price).quantize(quote_unit, rounding=ROUND_FLOOR)
        if out >= available:
            needed = ceil28(ceil28(available / price) / multiplier)
            gross = min(gross, needed.quantize(base_unit, rounding=ROUND_CEILING))
            out = min(available, (floor28(gross * multiplier) * price).quantize(quote_unit, rounding=ROUND_FLOOR))
        if not out:
            break
        base += floor28(gross * multiplier)
        quote -= out
        received += out
        remaining -= gross
        if not remaining or out < available:
            break
    if remaining:
        raise ValueError("the pre-swap snapshot cannot fully execute the recorded route")
    if bin_id == args.position_bin and args.removed:
        base -= (base * args.removed / supply).quantize(base_unit, rounding=ROUND_FLOOR)
        quote -= (quote * args.removed / supply).quantize(quote_unit, rounding=ROUND_FLOOR)
        supply -= args.removed
    seed_bin, seed_base, seed_quote, seed_supply = args.launchpad
    if seed_base or seed_quote:
        if seed_bin < bin_id and seed_base or seed_bin > bin_id and seed_quote:
            raise ValueError("launchpad seed violates placement at the post-swap active bin")
        if bin_id == seed_bin:
            minted, fees = deposit_amounts(price, (base, quote), supply, (seed_base, seed_quote), args.fee, units)
            if args.cap and (base + seed_base - fees[0] > args.cap or quote + seed_quote - fees[1] > args.cap):
                raise ValueError("launchpad seed exceeds the bin cap")
            if not minted or minted != seed_supply:
                raise ValueError("launchpad activation shares differ from the deposit quote")
            base += seed_base - fees[0]
            quote += seed_quote - fees[1]
            supply += minted
    return bin_id, received, base, quote, supply, base + quote


def custody_shortfall(args):
    rows = json.load(sys.stdin, parse_float=Decimal, parse_int=Decimal)
    custody = [Decimal(0), Decimal(0)]
    for row in rows:
        base, quote, _, _, _, pot_base, pot_quote = map(Decimal, row["result"])
        custody[0] += base + pot_base
        custody[1] += quote + pot_quote
    return [max(0, value - balance) for value, balance in zip(custody, args.balances)]


def split_amount(args):
    unit = Decimal(1).scaleb(-args.scale)
    direct = (args.amount * args.bps / 10_000).quantize(unit, rounding=ROUND_FLOOR)
    return direct, args.amount - direct


FARM_INDEX_SCALE = Decimal(1_000_000_000)


def farm_claim_delay(args):
    reward_unit = Decimal(1).scaleb(-args.reward_scale)
    delta = (reward_unit * FARM_INDEX_SCALE / args.stake).to_integral_value(rounding=ROUND_CEILING)
    required = (delta * args.total_stake - args.index_remainder) / FARM_INDEX_SCALE
    if args.rate <= 0 or args.budget <= 0 or required > args.budget:
        raise ValueError("insufficient farm reward budget or rate for one claimable unit")
    return [max(1, (required / args.rate).to_integral_value(rounding=ROUND_CEILING))]


def farm_rewards(args):
    reward_unit = Decimal(1).scaleb(-args.reward_scale)

    def accrue(elapsed, available, remainder):
        emission = min(elapsed * args.rate, available)
        if emission == 0:
            return Decimal(0), available, remainder
        scaled = emission * FARM_INDEX_SCALE + remainder
        delta = (scaled / args.total_stake).to_integral_value(rounding=ROUND_FLOOR)
        credit = floor28(args.stake * delta / FARM_INDEX_SCALE)
        return credit, available - emission, scaled - delta * args.total_stake

    first, remaining, remainder = accrue(args.claim_elapsed, args.budget, args.index_remainder)
    paid = first.quantize(reward_unit, rounding=ROUND_FLOOR)
    second, remaining, _ = accrue(args.unstake_elapsed, remaining, remainder)
    return (paid, args.stake - args.unstake, first - paid + second,
            args.total_stake - args.unstake, remaining, args.distributed + paid)


# The n3x hub's MAX_BASKET_TOTAL: the hub refuses a deposit that would take the
# three coins together past this many whole units (BasketCapExceeded).
N3X_MAX_BASKET_TOTAL = Decimal(10) ** 46


def deposit_on_target(basket, deposits, targets, tolerance):
    """The n3x hub's deposit_on_target: the largest coin deviation after the
    deposit is within the tolerance, or no larger than before it. Deviations
    are |10000 * coin - target * total|, compared cross-multiplied."""
    def largest_gap(coins):
        total = sum(coins)
        return max(abs(10000 * coin - target * total) for coin, target in zip(coins, targets))
    after = [balance + added for balance, added in zip(basket, deposits)]
    total_before, total_after = sum(basket), sum(after)
    if largest_gap(after) <= tolerance * total_after:
        return True
    if total_before == 0:
        return False
    return largest_gap(after) * total_before <= largest_gap(basket) * total_after


def basket_roundtrip(args):
    units = [Decimal(1).scaleb(-scale) for scale in args.scales[:3]]
    if any(value != value.quantize(unit, rounding=ROUND_FLOOR) for value, unit in zip(args.deposits, units)):
        raise ValueError("n3x deposit exceeds its asset definition precision")
    def fees(amounts, bps):
        return [(amount * bps / 10000).quantize(unit, rounding=ROUND_FLOOR)
                for amount, unit in zip(amounts, units)]
    mint_fees = fees(args.deposits, args.mint_bps)
    deposits = [amount - fee for amount, fee in zip(args.deposits, mint_fees)]
    if sum(args.basket) + sum(deposits) > N3X_MAX_BASKET_TOTAL:
        raise ValueError("n3x deposit takes the basket past its cap")
    if not deposit_on_target(args.basket, deposits, args.targets, args.tolerance):
        raise ValueError("n3x deposit is off the basket target")
    minted = sum(deposits).quantize(Decimal(1).scaleb(-args.scales[3]), rounding=ROUND_FLOOR)
    backed = [balance + added for balance, added in zip(args.basket, deposits)]
    gross = [(balance * minted / (args.supply + minted)).quantize(unit, rounding=ROUND_FLOOR)
             for balance, unit in zip(backed, units)]
    redeem_fee = sum(fees(gross, args.redeem_bps))
    balances = [before - paid for before, paid in zip(backed, gross)]
    return (minted, sum(mint_fees), redeem_fee, *balances,
            args.fees[0] + sum(mint_fees), args.fees[1] + redeem_fee)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    cmds = parser.add_subparsers(dest="command", required=True)
    seed = cmds.add_parser("seed")
    seed.add_argument("--active", type=int, required=True)
    seed.add_argument("--step", type=int, required=True)
    for name in ("fee", "base-scale", "quote-scale"):
        seed.add_argument("--" + name, type=int, required=True)
    seed.add_argument("--cap", type=Decimal, default=Decimal(0))
    seed.add_argument("--min-shares", type=Decimal, default=Decimal(0))
    for name in ("initial", "position", "next", "far"):
        seed.add_argument("--" + name, type=Decimal, nargs=2, required=True)
    topup = cmds.add_parser("topup")
    for name in ("active", "step", "base-scale", "quote-scale"):
        topup.add_argument("--" + name, type=int, required=True)
    for name in ("amount", "fee", "min-quote", "cap", "supply"):
        topup.add_argument("--" + name, type=Decimal, required=True)
    topup.add_argument("--reserves", type=Decimal, nargs=2, required=True)
    swap = cmds.add_parser("swap")
    for name in ("active", "step", "max-bins", "position-bin", "impact-cap", "base-scale", "quote-scale"):
        swap.add_argument("--" + name, type=int, required=True)
    for name in ("amount", "min-quote", "fee", "cap", "removed"):
        swap.add_argument("--" + name, type=Decimal, required=True)
    swap.add_argument("--launchpad", type=Decimal, nargs=4, required=True)
    custody = cmds.add_parser("custody-shortfall")
    custody.add_argument("--balances", type=Decimal, nargs=2, required=True)
    split = cmds.add_parser("split")
    split.add_argument("--amount", type=Decimal, required=True)
    split.add_argument("--bps", type=int, required=True)
    split.add_argument("--scale", type=int, required=True)
    farm = cmds.add_parser("farm")
    delay = cmds.add_parser("farm-claim-delay")
    for command in (farm, delay):
        command.add_argument("--reward-scale", type=int, required=True)
        for name in ("budget", "total-stake", "stake", "rate", "index-remainder"):
            command.add_argument("--" + name, type=Decimal, required=True)
    for name in ("unstake", "distributed", "claim-elapsed", "unstake-elapsed"):
        farm.add_argument("--" + name, type=Decimal, required=True)
    basket = cmds.add_parser("basket")
    basket.add_argument("--scales", type=int, nargs=4, required=True)
    for name, count in (("deposits", 3), ("basket", 3), ("fees", 2)):
        basket.add_argument("--" + name, type=Decimal, nargs=count, required=True)
    for name in ("supply", "mint-bps", "redeem-bps", "tolerance"):
        basket.add_argument("--" + name, type=Decimal, required=True)
    basket.add_argument("--targets", type=Decimal, nargs=3, required=True)
    args = parser.parse_args()
    results = {"custody-shortfall": custody_shortfall, "seed": seed_shares, "topup": route_topup, "swap": route_swap, "basket": basket_roundtrip,
               "split": split_amount, "farm": farm_rewards, "farm-claim-delay": farm_claim_delay}[args.command](args)
    print(" ".join(format(Decimal(value).normalize(), "f") for value in results))


if __name__ == "__main__":
    main()
