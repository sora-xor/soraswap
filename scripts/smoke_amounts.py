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
    offset = abs(bin_id) * step
    return (PPM + offset) / PPM if bin_id >= 0 else floor28(PPM / (PPM + offset))


def seed_shares(args):
    def liquidity(bin_id, amounts):
        base, quote = amounts
        return quote + floor28(base * bin_price(bin_id, args.step))

    initial = liquidity(args.active, args.initial)
    deposit = liquidity(args.active, args.position)
    # A new bin mints one share per unit of deposit value.
    return (initial + deposit, deposit, liquidity(args.active + args.step, args.next),
            liquidity(args.active + 2 * args.step, args.far))


def route_topup(args):
    base, quote = args.reserves
    if args.cap and base + args.amount > args.cap:
        raise ValueError("active bin base reserve would exceed the liquidity cap")
    output_unit = Decimal(1).scaleb(-args.quote_scale)
    effective = floor28(args.amount * (PPM - args.fee) / PPM)
    output = (effective * bin_price(args.active, args.step)).quantize(output_unit, rounding=ROUND_FLOOR)
    if output <= 0:
        raise ValueError("swap would return zero quote units")
    # Keep one additional transferable unit available after the public smoke swap.
    required = output + output_unit
    topup = max(0, required + args.min_quote - quote)
    if topup and args.cap and quote + topup > args.cap:
        raise ValueError("active bin quote reserve would exceed the liquidity cap")
    return required, topup


def route_swap(args):
    bins = json.load(sys.stdin, parse_float=Decimal, parse_int=Decimal)
    bins = [(int(row["bin_id"]), *map(Decimal, row["result"][:3])) for row in bins]
    indexed = [row for row in bins if row[0] >= args.active and row[3] > 0]
    start = next((i for i, row in enumerate(indexed) if row[2] > args.min_quote), None)
    if start is None:
        raise ValueError("no indexed quote liquidity is present in the pre-swap snapshot")
    start_price = bin_price(indexed[start][0], args.step)
    base_unit = Decimal(1).scaleb(-args.base_scale)
    quote_unit = Decimal(1).scaleb(-args.quote_scale)
    if args.amount.quantize(base_unit, rounding=ROUND_FLOOR) != args.amount:
        raise ValueError("swap input exceeds its asset definition precision")
    remaining, received = args.amount, Decimal(0)
    multiplier = (PPM - args.fee) / PPM
    for bin_id, base, quote, supply in indexed[start : start + args.max_bins]:
        price = bin_price(bin_id, args.step)
        impact = ((abs(price - start_price) / start_price)
                  .quantize(Decimal("1e-12"), rounding=ROUND_CEILING) * 10000)
        if args.impact_cap and impact.to_integral_value(rounding=ROUND_CEILING) > args.impact_cap:
            break
        gross = min(remaining, max(0, args.cap - base)) if args.cap else remaining
        available = max(0, quote - args.min_quote)
        gross = gross.quantize(base_unit, rounding=ROUND_FLOOR)
        out = (floor28(gross * multiplier) * price).quantize(quote_unit, rounding=ROUND_FLOOR)
        if out > available > 0:
            gross = min(gross, ceil28(ceil28(available / price) / multiplier).quantize(base_unit, rounding=ROUND_CEILING))
            out = (floor28(gross * multiplier) * price).quantize(quote_unit, rounding=ROUND_FLOOR)
        out = min(out, available).quantize(quote_unit, rounding=ROUND_FLOOR)
        if gross > 0 and out > 0:
            base += gross
            quote -= out
            received += out
            remaining -= gross
        if not remaining:
            break
    if remaining:
        raise ValueError("the pre-swap snapshot cannot fully execute the recorded route")
    if bin_id == args.position_bin:
        base -= min(args.collected[0], max(0, base - args.min_base))
        quote -= min(args.collected[1], max(0, quote - args.min_quote))
        if args.removed:
            base -= (base * args.removed / supply).quantize(base_unit, rounding=ROUND_FLOOR)
            quote -= (quote * args.removed / supply).quantize(quote_unit, rounding=ROUND_FLOOR)
            supply -= args.removed
    seed_bin, seed_base, seed_quote, seed_supply = args.launchpad
    if bin_id == seed_bin:
        base += seed_base
        quote += seed_quote
        supply += seed_supply
    return bin_id, received, base, quote, supply, base + quote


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


def basket_roundtrip(args):
    units = [Decimal(1).scaleb(-scale) for scale in args.scales[:3]]
    if any(value != value.quantize(unit, rounding=ROUND_FLOOR) for value, unit in zip(args.deposits, units)):
        raise ValueError("n3x deposit exceeds its asset definition precision")
    def fees(amounts, bps):
        return [(amount * bps / 10000).quantize(unit, rounding=ROUND_FLOOR)
                for amount, unit in zip(amounts, units)]
    mint_fees = fees(args.deposits, args.mint_bps)
    deposits = [amount - fee for amount, fee in zip(args.deposits, mint_fees)]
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
    for name in ("initial", "position", "next", "far"):
        seed.add_argument("--" + name, type=Decimal, nargs=2, required=True)
    topup = cmds.add_parser("topup")
    for name in ("active", "step", "quote-scale"):
        topup.add_argument("--" + name, type=int, required=True)
    for name in ("amount", "fee", "min-quote", "cap"):
        topup.add_argument("--" + name, type=Decimal, required=True)
    topup.add_argument("--reserves", type=Decimal, nargs=2, required=True)
    swap = cmds.add_parser("swap")
    for name in ("active", "step", "max-bins", "position-bin", "impact-cap", "base-scale", "quote-scale"):
        swap.add_argument("--" + name, type=int, required=True)
    for name in ("amount", "min-quote", "min-base", "fee", "cap", "removed"):
        swap.add_argument("--" + name, type=Decimal, required=True)
    swap.add_argument("--collected", type=Decimal, nargs=2, required=True)
    swap.add_argument("--launchpad", type=Decimal, nargs=4, required=True)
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
    for name in ("supply", "mint-bps", "redeem-bps"):
        basket.add_argument("--" + name, type=Decimal, required=True)
    args = parser.parse_args()
    results = {"seed": seed_shares, "topup": route_topup, "swap": route_swap, "basket": basket_roundtrip,
               "split": split_amount, "farm": farm_rewards, "farm-claim-delay": farm_claim_delay}[args.command](args)
    print(" ".join(format(Decimal(value).normalize(), "f") for value in results))


if __name__ == "__main__":
    main()
