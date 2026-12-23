"""Native asset and LP share quantity expectations for bootstrap and transaction smoke evidence."""

import argparse
import json
import sys
from decimal import Decimal, ROUND_CEILING, ROUND_FLOOR, getcontext

getcontext().prec = 400
UNIT = Decimal("1e-28")
PPM = Decimal(1_000_000)
# The pool rejects a mint or an exit that leaves a position with less than this.
MIN_POSITION_SHARES = Decimal("1e-12")
# Reject dust routes before setting min_out to the exact full-fill forecast.
SMOKE_MIN_OUT = Decimal(1)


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
    if min(initial, minted) < MIN_POSITION_SHARES:
        raise ValueError("active seeds must mint at least 1e-12 shares")
    if args.next[0] or args.far[1]:
        raise ValueError("the lower seed takes quote and the upper seed takes base")
    adjacent = [deposit_amounts(bin_price(args.active + offset, args.step), (0, 0), 0,
                                amounts, args.fee, units)[0]
                for offset, amounts in [(-1, args.next), (1, args.far)]]
    if min(adjacent) < MIN_POSITION_SHARES:
        raise ValueError("adjacent seeds must mint at least 1e-12 shares")
    reserves = [r + a - f for r, a, f in zip(args.initial, args.position, fees)]
    if args.cap and any(x > args.cap for pair in (args.initial, reserves, args.next, args.far) for x in pair):
        raise ValueError("seed reserve exceeds the bin cap")
    if minted < args.min_shares:
        raise ValueError("seed position mints fewer than its minimum shares")
    if args.mirror is not None:
        # mirror_state reports the unweighted reserve sum separately from
        # share supply, which depends on price and the composition fees.
        return (1, args.active, args.fee, args.step, *reserves, sum(reserves), initial + minted,
                *args.mirror, args.cap)
    growth = [floor28(f / initial) for f in fees]
    return initial + minted, minted, *adjacent, *reserves, *growth, *fees


def removal_amounts(base, quote, supply, shares, units):
    if not 0 < shares <= supply:
        raise ValueError("invalid removal for the position bin share supply")
    payouts = tuple((reserve * shares / supply).quantize(unit, rounding=ROUND_FLOOR)
                    for reserve, unit in zip((base, quote), units))
    if not any(payouts):
        raise ValueError("DLMM liquidity removal rounds to zero")
    return payouts


def launchpad_deposit(price, base, quote, supply, amounts, fee, units, cap):
    minted, fees = deposit_amounts(price, (base, quote), supply, amounts, fee, units)
    base += amounts[0] - fees[0]
    quote += amounts[1] - fees[1]
    if cap and (base > cap or quote > cap):
        raise ValueError("launchpad seed exceeds the bin cap")
    if minted < MIN_POSITION_SHARES:
        raise ValueError("launchpad seed must mint at least 1e-12 shares")
    return base, quote, minted


def route_topup(args):
    units = asset_units(args)
    price = bin_price(args.active, args.step)
    base, quote = args.reserves
    supply = args.supply
    # The runtime deposit is required in both scopes. Only seed a second
    # position if its net reserves still cannot cover the route.
    minted, fees = deposit_amounts(price, args.reserves, supply, args.position, args.fee, units)
    if minted < max(MIN_POSITION_SHARES, args.min_shares):
        raise ValueError("runtime DLMM deposit cannot mint the required shares")
    base += args.position[0] - fees[0]
    quote += args.position[1] - fees[1]
    supply += minted
    if args.cap and quote > args.cap:
        raise ValueError("runtime DLMM deposit exceeds the quote cap")
    if args.amount <= 0 or args.amount != args.amount.quantize(units[0], rounding=ROUND_FLOOR):
        raise ValueError("invalid swap input")
    if args.cap and base + args.amount > args.cap:
        raise ValueError("insufficient input headroom after the runtime DLMM deposit")
    net_input = floor28(args.amount * (PPM - args.fee) / PPM)
    output = (net_input * price).quantize(units[1], rounding=ROUND_FLOOR)
    if output <= 0:
        raise ValueError("swap would return zero quote units")
    if output < SMOKE_MIN_OUT:
        raise ValueError("swap output is below the smoke minimum")
    required = output + units[1]
    shortfall = (required + args.min_quote - quote).quantize(units[1], rounding=ROUND_CEILING)
    topup, extra_quote, extra_shares = quote_topup(args, price, base, quote, supply, shortfall, units)
    quote += extra_quote
    supply += extra_shares
    pre_swap = base, quote, supply

    # The extra quote atom keeps this swap entirely in the active bin. The
    # public position must be redeemable after the swap and any launchpad seed.
    base += net_input
    quote -= output
    if args.launchpad:
        base, quote, seed_shares = launchpad_deposit(price, base, quote, supply, args.launchpad,
                                                     args.fee, units, args.cap)
        supply += seed_shares
    removal_amounts(base, quote, supply, minted, units)
    return topup, minted, *pre_swap


def quote_topup(args, price, base, quote, supply, shortfall, units):
    if shortfall <= 0:
        return 0, 0, 0
    if args.cap and quote + shortfall > args.cap:
        raise ValueError("active bin quote reserve would exceed the liquidity cap")

    # A larger transfer can pay a larger rounded fee and deliver *less*
    # liquidity. Net deposit is therefore not a binary-search predicate.
    # First cover the shortfall and the cost of the smallest position.
    atom = units[1]
    base_value = base * price
    total = base_value + quote
    target = max(shortfall, (MIN_POSITION_SHARES * total / supply).quantize(atom, rounding=ROUND_CEILING))
    topup = target
    while True:
        if args.max_topup is not None and topup > args.max_topup:
            raise ValueError("DLMM route top-up exceeds the signer preflight budget")
        shares, charges = deposit_amounts(price, (base, quote), supply, (Decimal(0), topup), args.fee, units)
        net = topup - charges[1]
        if shares >= MIN_POSITION_SHARES and net >= shortfall:
            break

        # Once a quote deposit claims base, every larger deposit does too.
        # With unrounded shares the implicit swap is x * base_value / (total + x).
        # Flooring shares and the quote claim can only increase that amount.
        # This increasing lower bound lets us skip provably insufficient atoms.
        if topup == target:
            # Jump to the positive root of (x - target)(total + x) = k * base_value * x.
            # Without this step the walk can advance one atom at a time near a 50% fee.
            offset = target + base_value * args.fee / (PPM - args.fee) - total
            root = (offset + (offset * offset + 4 * target * total).sqrt()) / 2
            topup = max(topup, root.quantize(atom, rounding=ROUND_FLOOR))
            if topup > target:
                continue
        implicit = (topup * base_value / (total + topup)).quantize(atom, rounding=ROUND_CEILING)
        fee_floor = (implicit * args.fee / (PPM - args.fee)).quantize(atom, rounding=ROUND_CEILING)
        topup = max(topup + atom, target + fee_floor)
    if args.cap and quote + net > args.cap:
        raise ValueError("active bin quote reserve would exceed the liquidity cap")
    return topup, net, shares


def base_bin_quote(amount, reserves, units, price, multiplier, minimum, cap):
    base, quote = reserves
    base_unit, quote_unit = units
    available = max(Decimal(0), quote - minimum).quantize(quote_unit, rounding=ROUND_FLOOR)
    gross = min(amount, max(Decimal(0), cap - base)) if cap else amount
    gross = gross.quantize(base_unit, rounding=ROUND_FLOOR)
    out = (floor28(gross * multiplier) * price).quantize(quote_unit, rounding=ROUND_FLOOR)
    return gross, available, min(out, available)


def bin_quote(args):
    payload = json.load(sys.stdin)
    units = asset_units(args)
    amount, fee = Decimal(payload["amount_in"]), Decimal(payload["fee_pips"])
    if (payload["input_is_base"] != "1" or not 0 <= fee < PPM or amount <= 0
            or amount.quantize(units[0], rounding=ROUND_FLOOR) != amount):
        raise ValueError("invalid base bin quote")
    price = bin_price(int(payload["bin_id"]), int(payload["bin_step"]))
    reserves = Decimal(payload["reserve_base"]), Decimal(payload["reserve_quote"])
    _, _, out = base_bin_quote(amount, reserves, units, price, (PPM - fee) / PPM,
                               Decimal(payload["min_reserve_quote"]), Decimal(payload["bin_liquidity_cap"]))
    return (out,)


def route_swap(args):
    bins = json.load(sys.stdin, parse_float=Decimal, parse_int=Decimal)
    book = {int(row["bin_id"]): tuple(map(Decimal, row["result"][:3])) for row in bins}
    indexed = sorted((key for key in book if key <= args.active), reverse=True)
    start_price = bin_price(args.active, args.step)
    units = asset_units(args)
    base_unit = units[0]
    if (not 0 <= args.fee < PPM or args.amount <= 0
            or args.amount.quantize(base_unit, rounding=ROUND_FLOOR) != args.amount):
        raise ValueError("invalid fee or swap input")
    remaining, received = args.amount, Decimal(0)
    multiplier = (PPM - args.fee) / PPM
    for bin_id in indexed[:args.max_bins]:
        base, quote, supply = book[bin_id]
        price = bin_price(bin_id, args.step)
        impact = ((abs(price - start_price) / start_price)
                  .quantize(Decimal("1e-12"), rounding=ROUND_CEILING) * 10000)
        if args.impact_cap and impact.to_integral_value(rounding=ROUND_CEILING) > args.impact_cap:
            break
        gross, available, out = base_bin_quote(remaining, (base, quote), units, price, multiplier,
                                               args.min_quote, args.cap)
        if not available:
            continue
        if out == available:
            needed = (ceil28(available / price) / multiplier).quantize(base_unit, rounding=ROUND_CEILING)
            gross = min(gross, needed)
        if not out:
            break
        base += floor28(gross * multiplier)
        quote -= out
        book[bin_id] = base, quote, supply
        received += out
        remaining -= gross
        if not remaining or out < available:
            break
    if remaining:
        raise ValueError("the pre-swap snapshot cannot fully execute the recorded route")
    if received < SMOKE_MIN_OUT:
        raise ValueError("swap output is below the smoke minimum")
    if args.removed:
        if args.position_shares is not None and args.removed > args.position_shares:
            raise ValueError("removal exceeds the DLMM position shares")
        if args.position_shares is not None and 0 < args.position_shares - args.removed < MIN_POSITION_SHARES:
            raise ValueError("removal leaves less than 1e-12 shares in the DLMM position")
        if args.position_bin not in book:
            raise ValueError("invalid removal for the position bin share supply")
        base_out, quote_out = removal_amounts(*book[args.position_bin], args.removed, units)
        if bin_id == args.position_bin:
            base -= base_out
            quote -= quote_out
            supply -= args.removed
            if supply == 0:
                base = quote = Decimal(0)
    seed_bin, seed_base, seed_quote, seed_supply = args.launchpad
    if seed_base or seed_quote:
        if seed_bin < bin_id and seed_base or seed_bin > bin_id and seed_quote:
            raise ValueError("launchpad seed violates placement at the post-swap active bin")
        if bin_id == seed_bin:
            base, quote, minted = launchpad_deposit(price, base, quote, supply, (seed_base, seed_quote),
                                                   args.fee, units, args.cap)
            if not args.preview_launchpad and minted != seed_supply:
                raise ValueError("launchpad activation shares differ from the deposit quote")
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


def balance_row(asset, labels, **amounts):
    # Emit numeric report fields without a lossy conversion through float.
    fields = [f'"asset_id":{json.dumps(asset)}', f'"labels":{json.dumps(labels)}']
    for key, amount in amounts.items():
        if not amount.is_finite() or amount < 0:
            raise ValueError(f"invalid {key} for {asset}")
        fields.append(f'"{key}":{amount:f}')
    return "{" + ",".join(fields) + "}"


def preflight_balances(args):
    grouped = {}
    for asset, label, raw in args.spend:
        amount = Decimal(raw)
        if not amount.is_finite() or amount < 0:
            raise ValueError(f"invalid smoke spend for {label}")
        if amount:
            grouped.setdefault(asset, []).append((label, amount))

    rows = []
    for asset, spends in sorted(grouped.items()):
        labels, amounts = zip(*spends)
        rows.append(balance_row(asset, labels, required=sum(amounts)))
    print("[" + ",".join(rows) + "]")


def check_balances(args):
    balances = {asset: Decimal(value) for asset, value in args.balance}
    current, shortages = [], []
    for row in json.load(sys.stdin, parse_float=Decimal, parse_int=Decimal):
        asset, labels, required = row["asset_id"], row["labels"], row["required"]
        balance = balances[asset]
        current.append(balance_row(asset, labels, required=required, balance=balance))
        if balance < required:
            shortages.append(balance_row(asset, labels, required=required, balance=balance, missing=required - balance))
    print('{"required":[' + ",".join(current) + '],"deficiencies":[' + ",".join(shortages) + ']}')


def xor_topup(args):
    if not 0 <= args.scale <= 28:
        raise ValueError("invalid USDT settlement scale")
    rows = json.load(sys.stdin, parse_float=Decimal, parse_int=Decimal)
    required = {row["asset_id"]: row["required"] for row in rows}
    if args.xor not in required:
        return [0]
    shortfall = required[args.xor] + args.buffer - args.xor_balance
    # The preflight omits assets with no booked spend.
    surplus = args.usdt_balance - required.get(args.usdt, Decimal(0))
    if shortfall <= 0 or surplus <= 0:
        return [0]
    # Keep the smoke's minimum requested size subordinate to both spend limits.
    amount = min(max(shortfall, Decimal(1000)), args.max_usdt, surplus)
    return [amount.quantize(Decimal(1).scaleb(-args.scale), rounding=ROUND_FLOOR)]


def split_amount(amount, bps, scale):
    unit = Decimal(1).scaleb(-scale)
    direct = (amount * bps / 10_000).quantize(unit, rounding=ROUND_FLOOR)
    return direct, amount - direct


def hook_amounts(args):
    """Plan a single base-asset slice using the manager's current limits."""
    from normalize_contract_view_response import canonical_numeric_text

    def quantity(value, label):
        return Decimal(canonical_numeric_text(value, "Quantity", label))

    def integer(value, label):
        return int(canonical_numeric_text(value, "Int", label))

    amount = quantity(args.amount, "input")
    minimum = quantity(args.minimum, "minimum")
    output = quantity(args.output, "output")
    interval = integer(args.interval, "interval")
    if amount <= 0 or not 0 < minimum <= output or interval <= 0:
        raise ValueError("positive input, minimum and interval required, output must meet the minimum")
    if not 0 <= args.scale <= 28 or -amount.as_tuple().exponent > args.scale:
        raise ValueError("TWAMM input exceeds the XOR asset scale")
    if args.limits is None:
        return
    base_min, _, max_wait, _ = args.limits
    max_wait = integer(max_wait, "maximum TWAMM wait")
    if amount < quantity(base_min, "minimum base slice") or interval > max_wait:
        raise ValueError("order violates the current TWAMM minimum slice or maximum wait")
    if args.block is None:
        return
    height = integer(args.block, "scheduling block height")
    if height <= 0:
        raise ValueError("a positive scheduling block height is required")
    start = height + min(12, max_wait)
    return start, integer(str(start + interval), "next slot")


def rwa_amounts(args):
    """Match request_redemption's NAV rounding and the post-settlement supply."""
    from normalize_contract_view_response import canonical_numeric_text

    def number(label, kind):
        return Decimal(canonical_numeric_text(getattr(args, label), kind, label))

    nav = number("nav", "Decimal")
    shares = number("shares", "Quantity")
    redeemed = number("redeemed", "Quantity")
    if number("initial_nav", "Decimal") <= 0 or number("initial_shares", "Quantity") <= 0:
        raise ValueError("the initial NAV and supply must be positive")
    if nav <= 0 or not 0 < redeemed <= shares:
        raise ValueError("positive NAV and enough outstanding shares are required")
    share_scale, nav_scale = args.scales
    if not all(0 <= scale <= 28 for scale in args.scales):
        raise ValueError("invalid n3x or USDT scale")
    if -redeemed.as_tuple().exponent > share_scale:
        raise ValueError("redemption exceeds the n3x asset scale")
    payout = (redeemed * nav).quantize(Decimal(1).scaleb(-nav_scale), rounding=ROUND_FLOOR)
    if not payout:
        raise ValueError("redemption pays less than one USDT base unit")
    outstanding = shares - redeemed
    for value, label in ((payout, "payout"), (outstanding, "remaining supply")):
        canonical_numeric_text(format(value.normalize(), "f"), "Quantity", label)
    return payout, outstanding


def validate_operator_smoke(args):
    """Reject an unpayable bond or unusable heartbeat before registering a service."""
    from normalize_contract_view_response import canonical_numeric_text

    minimum = Decimal(canonical_numeric_text(args.minimum, "Quantity", "minimum bond"))
    bond = Decimal(canonical_numeric_text(args.bond, "Quantity", "bond"))
    health = Decimal(canonical_numeric_text(args.health, "Decimal", "heartbeat health"))
    slot = int(canonical_numeric_text(args.slot, "Int", "heartbeat slot"))
    if not 0 < minimum <= bond:
        raise ValueError("bond must cover the positive minimum")
    if not 0 <= args.scale <= 28 or -bond.as_tuple().exponent > args.scale:
        raise ValueError("bond exceeds the XOR asset scale")
    if not 5_000 <= health <= 10_000 or slot <= 0:
        raise ValueError("a positive slot and health between 5000 and 10000 bps are required")
    if args.block is not None and slot > int(canonical_numeric_text(args.block, "Int", "current block")):
        raise ValueError("heartbeat slot exceeds the observed block height")


def intent_amounts(args):
    """Validate both sides before escrow, then derive the fee and deadline at open."""
    from normalize_contract_view_response import canonical_numeric_text

    def integer(value, label):
        return int(canonical_numeric_text(value, "Int", label))

    def quantity(value, label):
        return Decimal(canonical_numeric_text(value, "Quantity", label))

    amount = quantity(args.amount, "input")
    output = quantity(args.output, "output")
    minimum = quantity(args.minimum, "minimum")
    bps = integer(args.bps, "solver fee")
    offset = integer(args.offset, "deadline offset")
    deadline = integer(args.deadline, "deadline") if args.deadline else None
    if amount <= 0 or not 0 < minimum <= output:
        raise ValueError("positive input and minimum required, output must meet the minimum")
    if not 0 <= bps <= 10_000 or integer(args.nonce, "nonce") < 0:
        raise ValueError("invalid solver fee or nonce")
    # Only the actual transfers must fit their respective asset scales.
    for value, scale, asset in zip((amount, output), args.scales, ("XOR", "USDT")):
        if not 0 <= scale <= 28 or -value.as_tuple().exponent > scale:
            raise ValueError(f"amount exceeds the {asset} asset scale")
    if offset <= 0 or (deadline is None and offset < 2) or (deadline is not None and deadline < 2):
        raise ValueError("deadline must allow separate open and fill blocks")
    if args.block is None:
        return None
    current = integer(args.block, "current block")
    if current <= 0:
        raise ValueError("a positive current block height is required")
    if deadline is None:
        deadline = integer(str(current + offset), "deadline")
    if deadline < current + 2:
        raise ValueError("deadline must allow separate open and fill blocks")
    fee, _ = split_amount(amount, bps, args.scales[0])
    return fee, deadline, args.custody + amount


def perps_amounts(args):
    """Validate both trades before opening either, then quote against live pool balances."""
    from normalize_contract_view_response import canonical_numeric_text

    def integers(values):
        return [int(canonical_numeric_text(value, "Int", "perps")) for value in values]

    size, entry, exit_mark = integers(args.trade)
    initial, added, removed = integers(args.margin)
    leverage, stress_leverage, maximum = integers(args.leverage)
    maintenance, fee, cap, clamp = integers(args.risk)
    rate, mark, index = integers(args.funding)
    collateral, stress, healthy, limit = integers(args.liquidation)
    if size == 0 or min(entry, exit_mark, initial, added, removed, collateral, stress, healthy, mark, index) <= 0:
        raise ValueError("size must be nonzero and all prices and collateral amounts positive")
    if maximum <= 10_000 or not 0 <= fee <= maintenance or not 0 < maintenance * maximum < 100_000_000:
        raise ValueError("invalid market leverage, maintenance margin or liquidation fee")
    if not (0 < leverage <= maximum and 0 < stress_leverage <= maximum and 1 <= limit <= 4):
        raise ValueError("requested leverage or liquidation scan limit out of range")
    if abs(size) > cap or not 0 <= clamp <= 10_000 or (clamp and abs(size) * 10_000 > cap * clamp):
        raise ValueError("size exceeds the market cap or utilisation clamp")
    funding = rate * (mark - index) // 10_000
    if not 0 < rate <= 10_000 or funding <= 0:
        raise ValueError("funding sync must return a positive rate")

    def notional(price):
        return (abs(size) * price + 9_999) // 10_000

    def pnl(price):
        return size * (price - entry) // 10_000

    def required(price):
        return (notional(price) * maintenance + 9_999) // 10_000

    # Funding accrues at every trade, but the mark then equals the index price.
    # sync_funding only quotes the rate, and add_margin settles without accruing.
    # remove_margin uses the market cap at the original entry mark.
    remaining = initial + added - removed
    for name, margin, lev in (("opening", initial, leverage), ("after removal", remaining, maximum),
                              ("liquidation opening", collateral, stress_leverage)):
        if margin * lev < notional(entry) * 10_000:
            raise ValueError(f"insufficient initial margin for {name}")
    equity = collateral + pnl(stress)
    if not 0 <= equity < required(stress):
        raise ValueError("stress mark must leave nonnegative equity below maintenance")
    reward = collateral * fee // 10_000
    if not 0 < reward < equity:
        raise ValueError("stress mark and fee must pay both the keeper and the owner")
    if collateral + pnl(healthy) < required(healthy):
        raise ValueError("recovery mark must restore equity to maintenance")
    if args.pool is None:
        return

    balance, reserved_funding, general = integers(args.pool)
    if min(reserved_funding, general) < 0 or balance != reserved_funding + general:
        raise ValueError("funding balances do not reconcile with the unreserved pool")
    realized = max(-remaining, min(pnl(exit_mark), general))
    residual = max(0, min(equity, collateral + general - realized) - reward)
    liquidation_pnl = reward + residual - collateral
    return (funding, remaining + realized, realized, reward, residual,
            liquidation_pnl, reward + residual, balance - realized - liquidation_pnl)


def referral_amounts(args):
    from normalize_contract_view_response import canonical_numeric_text

    amount = Decimal(canonical_numeric_text(args.amount, "Quantity", "accrual"))
    threshold = Decimal(canonical_numeric_text(args.claim_threshold, "Quantity", "claim threshold"))
    direct = int(canonical_numeric_text(args.direct_bps, "Int", "direct share"))
    parent = int(canonical_numeric_text(args.parent_bps, "Int", "parent share"))
    if not (0 <= args.scale <= 28 and amount == amount.quantize(Decimal(1).scaleb(-args.scale))):
        raise ValueError("accrual must fit the reward asset scale")
    if min(direct, parent) < 0 or direct + parent != 10_000:
        raise ValueError("direct and parent shares must be nonnegative and sum to 10000 bps")
    shares = split_amount(amount, direct, args.scale)
    # The smoke claims both balances immediately after a single accrual.
    if not 0 < threshold <= min(shares):
        raise ValueError("both shares must satisfy the positive claim threshold")
    return shares


def launchpad_amounts(args):
    from normalize_contract_view_response import canonical_numeric_text

    def quantity(name):
        return Decimal(canonical_numeric_text(getattr(args, name), "Quantity", name))

    if not (0 <= args.sale_scale <= 28 and 0 <= args.payment_scale <= 28):
        raise ValueError("invalid launchpad asset scale")
    sale_unit = Decimal(1).scaleb(-args.sale_scale)
    payment_unit = Decimal(1).scaleb(-args.payment_scale)
    payment, seed, refund = map(quantity, ("payment", "seed_payment", "refund_payment"))
    if any(value != value.quantize(payment_unit) for value in (payment, seed, refund)):
        raise ValueError("payments must fit the payment asset scale")
    # The smoke configures both sales at unit price 1. Only the allocation
    # rounds down to the sale asset's precision. A refund returns all payment.
    sold = payment.quantize(sale_unit, rounding=ROUND_FLOOR)
    refund_sale = refund.quantize(sale_unit, rounding=ROUND_FLOOR)
    if not sold or not refund_sale:
        raise ValueError("contribution would produce zero sale output")
    if not (1 <= payment <= 100_000 and 0 < seed <= payment):
        raise ValueError("sale payment must meet its caps and cover the positive seed payment")
    if not refund < quantity("refund_soft_cap") <= 100_000:
        raise ValueError("refund payment must be below its soft cap and the cap at most 100000")
    inventory = sold if args.claim_inventory is None else quantity("claim_inventory")
    seed_sale = quantity("seed_sale")
    if any(value != value.quantize(sale_unit) for value in (inventory, seed_sale)):
        raise ValueError("claim and seed inventory must fit the sale asset scale")
    if seed_sale <= 0:
        raise ValueError("seed inventory must be positive")
    if inventory < sold:
        raise ValueError("insufficient claim inventory for the sold allocation")
    return inventory, sold, inventory - sold, payment - seed, refund_sale


def option_amounts(args):
    if not 0 <= args.scale <= 28:
        raise ValueError("invalid options settlement scale")
    unit = Decimal(1).scaleb(-args.scale)
    multiplier = Decimal(args.multiplier_bps) / 10_000
    shout, strike, record, exercise = args.shout
    outperformance, base_return, quote_return = args.outperformance

    def settle(value):
        return value.quantize(unit, rounding=ROUND_FLOOR)

    def premium(notional, rate, bump):
        # The contract rounds the base premium before charging the surcharge.
        base = settle(notional * rate / 10_000)
        return base + settle(base * bump / 10_000)

    shout_locked = settle(shout * multiplier)
    outperformance_locked = settle(outperformance * multiplier)
    intrinsic = max(0, max(record, exercise) - strike)
    spread = max(0, base_return - quote_return)
    # The factory applies both rates to the original notional and rounds
    # once. The separately rounded collateral only caps the payout.
    shout_payout = settle(shout * intrinsic / 10_000)
    outperformance_payout = settle(outperformance * spread * multiplier / 10_000)
    return (shout_locked, outperformance_locked,
            min(shout_locked, shout_payout), min(outperformance_locked, outperformance_payout),
            premium(shout, args.premium_bps[0], args.bump_bps[0]),
            premium(outperformance, args.premium_bps[1], args.bump_bps[1]))


def option_treasury(args):
    balance, reserved, surplus, accrued, settled = map(Decimal, args.baseline)
    shout_before, shout_after, out_before, out_after = args.writer_balances
    refunds = (shout_before - shout_after) + (out_before - out_after)
    premiums, collateral, payouts = (sum(pair) for pair in zip(args.shout, args.outperformance))
    # Writer funds and premiums increase custody, but any unspent remainder
    # belongs to the writer and does not increase the factory's surplus.
    return (balance - refunds + premiums + collateral - payouts, reserved, surplus,
            accrued + premiums, settled + payouts)


def margin_locked_health(collateral, exposure, weight, threshold):
    from normalize_contract_view_response import canonical_numeric_text

    if not (0 < weight <= 10_000 and 0 < threshold <= 10_000):
        raise ValueError("risk weight and liquidation threshold must be in (0, 10000]")
    if collateral <= 0 or exposure <= 0:
        raise ValueError("collateral and exposure must be positive")
    weighted = exposure * weight
    health = floor28(collateral * 100_000_000 / weighted)
    if health >= threshold:
        raise ValueError("risk-weighted exposure must make the account liquidatable")
    # recalc scales both sides by 10^28 when the product needs extra places.
    denominator = weighted if floor28(weighted) == weighted else weighted.scaleb(28)
    canonical_numeric_text(format(denominator.normalize(), "f"), "Decimal", "weighted exposure")
    return health


def validate_margin_evidence(raw):
    from normalize_contract_view_response import canonical_numeric_text, parse_exact_json

    views = parse_exact_json(raw, parse_float=Decimal)["view_results"]

    def amount(value):
        if type(value) not in (int, Decimal):
            raise ValueError("expected a numeric margin view")
        number = Decimal(value)
        if number.adjusted() > 153 or number.as_tuple().exponent < -28:
            raise ValueError("margin value exceeds the contract numeric range")
        canonical_numeric_text(format(number, "f"), "Quantity", "margin view")
        return number

    market = views["margin_market_state"]
    locked = views["margin_locked_health"]
    if not isinstance(market, list) or not isinstance(locked, list):
        raise ValueError("missing margin market or locked account")
    registered, weight, threshold = map(amount, market)
    opened, collateral, exposure, health, count = map(amount, locked)
    if (registered, opened, count) != (1, 1, 0) or amount(views["margin_exposure_approval"]) != exposure:
        raise ValueError("expected an approved, newly locked margin position")
    if health != margin_locked_health(collateral, exposure, weight, threshold):
        raise ValueError("locked margin health does not match the market and exposure")


def margin_amounts(args):
    """Check liquidation before deposit and predict the exact locked health and custody."""
    from normalize_contract_view_response import canonical_numeric_text

    def amount(name, kind="Quantity"):
        return Decimal(canonical_numeric_text(getattr(args, name), kind, name))

    collateral = amount("collateral")
    exposure = amount("exposure")
    withdraw = amount("withdraw")
    weight = amount("risk_weight", "Decimal")
    threshold = amount("threshold", "Decimal")
    if not (0 < withdraw <= collateral and exposure > 0):
        raise ValueError("exposure and withdrawal must be positive and withdrawal cannot exceed collateral")
    if not 0 <= args.scale <= 28:
        raise ValueError("invalid collateral asset scale")
    unit = Decimal(1).scaleb(-args.scale)
    if any(value != value.quantize(unit, rounding=ROUND_FLOOR) for value in (collateral, withdraw)):
        raise ValueError("deposit and withdrawal must fit the collateral asset scale")
    health = margin_locked_health(collateral, exposure, weight, threshold)
    # liquidation_seizure computes the amount owed before capping at collateral.
    owed = (exposure * Decimal("1.05")).quantize(unit, rounding=ROUND_FLOOR)
    canonical_numeric_text(format(owed.normalize(), "f"), "Quantity", "liquidation amount")
    if args.custody is None:
        return
    if not args.custody.is_finite() or args.custody < 0:
        raise ValueError("invalid margin custody balance")
    funded = args.custody + collateral
    canonical_numeric_text(format(funded.normalize(), "f"), "Quantity", "funded margin custody")
    return health, funded


FARM_INDEX_SCALE = Decimal(1_000_000_000)


def validate_farm_smoke(args):
    from normalize_contract_view_response import canonical_numeric_text

    def amount(name, asset, scale):
        value = Decimal(canonical_numeric_text(getattr(args, name), "Quantity", name))
        if value <= 0 or not 0 <= scale <= 28 or -value.as_tuple().exponent > scale:
            raise ValueError(f"{name} must be positive and fit the {asset} asset scale")
        return value

    amount("fund", "XOR", args.reward_scale)
    if amount("unstake", "n3x", args.stake_scale) > amount("stake", "n3x", args.stake_scale):
        raise ValueError("unstake exceeds the new farm position's stake")
    claim = int(canonical_numeric_text(args.claim_slot, "Int", "claim slot"))
    unstake = int(canonical_numeric_text(args.unstake_slot, "Int", "unstake slot"))
    if not 0 < claim <= unstake < 2**64:
        raise ValueError("farm slots must be positive block heights with unstake no earlier than claim")


def farm_start(args):
    if (args.total_stake < args.stake or not 0 <= args.stake_debt < args.stake
            or not 0 <= args.index_remainder < args.total_stake
            or not 0 <= args.stake_index <= args.fund_index):
        raise ValueError("invalid farm stake or reward index snapshots")
    return args.fund_index - args.stake_index, args.stake_debt


def farm_claim_delay(args):
    reward_unit = Decimal(1).scaleb(-args.reward_scale)
    pending, debt = farm_start(args)
    # Solve for the emission needed to reach one transferable unit, including
    # the fractional index and excluding carry from before this stake.
    shortfall = reward_unit * FARM_INDEX_SCALE + debt - pending * args.stake
    # Keep the threshold as a cross product up to the final slot ceiling.
    required = shortfall * args.total_stake - args.index_remainder * args.stake
    weight = FARM_INDEX_SCALE * args.stake
    if required <= 0:
        return [1]
    if args.rate <= 0 or required > args.budget * weight:
        raise ValueError("insufficient farm reward budget or rate for one claimable unit")
    return [(required / (args.rate * weight)).to_integral_value(rounding=ROUND_CEILING)]


def farm_rewards(args):
    reward_unit = Decimal(1).scaleb(-args.reward_scale)

    def accrue(elapsed, available, remainder, pending, debt):
        emission = min(elapsed * args.rate, available)
        if emission:
            scaled = emission * FARM_INDEX_SCALE + remainder
            delta = (scaled / args.total_stake).to_integral_value(rounding=ROUND_FLOOR)
            remainder = scaled - delta * args.total_stake
            pending += delta
        share = floor28(remainder * args.stake / args.total_stake)
        earned = args.stake * pending + share - debt
        credit = floor28(max(Decimal(0), earned) / FARM_INDEX_SCALE)
        if args.stake == args.total_stake:
            remainder = share = Decimal(0)
        return credit, available - emission, remainder, share

    first, remaining, remainder, debt = accrue(args.claim_elapsed, args.budget, args.index_remainder,
                                              *farm_start(args))
    paid = first.quantize(reward_unit, rounding=ROUND_FLOOR)
    second, remaining, _, _ = accrue(args.unstake_elapsed, remaining, remainder, 0, debt)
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
    if any(not 0 <= scale <= 28 for scale in args.scales):
        raise ValueError("invalid n3x asset scale")
    if any(amount < 0 for amount in args.deposits):
        raise ValueError("negative n3x deposit")
    if any(amount > N3X_MAX_BASKET_TOTAL for amount in args.deposits):
        raise ValueError("n3x deposit exceeds the per-asset cap")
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
    if minted <= 0:
        raise ValueError("n3x mint rounds to zero")
    backed = [balance + added for balance, added in zip(args.basket, deposits)]
    gross = [(balance * minted / (args.supply + minted)).quantize(unit, rounding=ROUND_FLOOR)
             for balance, unit in zip(backed, units)]
    redeem_fees = fees(gross, args.redeem_bps)
    # quote_redeem sums the net leg payouts. Per-asset rounding can leave
    # backing in the basket even when the smoke burns its entire mint.
    payouts = [amount - fee for amount, fee in zip(gross, redeem_fees)]
    redeemed = sum(payouts)
    if redeemed <= 0:
        raise ValueError("n3x redemption rounds to zero")
    balances = [before - paid for before, paid in zip(backed, gross)]
    return (minted, sum(mint_fees), sum(redeem_fees), *balances,
            args.fees[0] + sum(mint_fees), args.fees[1] + sum(redeem_fees), redeemed, *payouts)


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
    seed.add_argument("--mirror", nargs=4, type=Decimal, metavar=("IMPACT_BPS", "MIN_BASE", "MIN_QUOTE", "MAX_BINS"))
    for name in ("initial", "position", "next", "far"):
        seed.add_argument("--" + name, type=Decimal, nargs=2, required=True)
    topup = cmds.add_parser("topup")
    for name in ("active", "step", "base-scale", "quote-scale"):
        topup.add_argument("--" + name, type=int, required=True)
    for name in ("amount", "fee", "min-quote", "cap", "supply"):
        topup.add_argument("--" + name, type=Decimal, required=True)
    topup.add_argument("--reserves", type=Decimal, nargs=2, required=True)
    topup.add_argument("--position", type=Decimal, nargs=2, required=True)
    topup.add_argument("--min-shares", type=Decimal, required=True)
    topup.add_argument("--max-topup", type=Decimal)
    topup.add_argument("--launchpad", type=Decimal, nargs=2)
    sample = cmds.add_parser("bin-quote")
    for name in ("base-scale", "quote-scale"):
        sample.add_argument("--" + name, type=int, required=True)
    swap = cmds.add_parser("swap")
    swap.add_argument("--position-shares", type=Decimal)
    for name in ("active", "step", "max-bins", "position-bin", "impact-cap", "base-scale", "quote-scale"):
        swap.add_argument("--" + name, type=int, required=True)
    for name in ("amount", "min-quote", "fee", "cap", "removed"):
        swap.add_argument("--" + name, type=Decimal, required=True)
    swap.add_argument("--launchpad", type=Decimal, nargs=4, required=True)
    swap.add_argument("--preview-launchpad", action="store_true")
    custody = cmds.add_parser("custody-shortfall")
    custody.add_argument("--balances", type=Decimal, nargs=2, required=True)
    balances = cmds.add_parser("preflight-balances")
    balances.add_argument("--spend", nargs=3, action="append", required=True,
                          metavar=("ASSET", "LABEL", "AMOUNT"))
    check = cmds.add_parser("check-balances")
    check.add_argument("--balance", nargs=2, action="append", default=[], metavar=("ASSET", "AMOUNT"))
    autofund = cmds.add_parser("xor-topup")
    autofund.add_argument("--xor", required=True)
    autofund.add_argument("--usdt", required=True)
    autofund.add_argument("--scale", type=int, required=True)
    for name in ("xor-balance", "usdt-balance", "buffer", "max-usdt"):
        autofund.add_argument("--" + name, type=Decimal, required=True)
    split = cmds.add_parser("split")
    split.add_argument("--amount", type=Decimal, required=True)
    split.add_argument("--bps", type=int, required=True)
    split.add_argument("--scale", type=int, required=True)
    hook = cmds.add_parser("hook")
    for name in ("amount", "minimum", "output", "interval"):
        hook.add_argument("--" + name, required=True)
    hook.add_argument("--scale", type=int, required=True)
    hook.add_argument("--limits", type=json.loads)
    hook.add_argument("--block")
    rwa = cmds.add_parser("rwa")
    for name in ("initial-nav", "initial-shares", "nav", "shares", "redeemed"):
        rwa.add_argument("--" + name, required=True)
    rwa.add_argument("--scales", type=int, nargs=2, required=True)
    operator = cmds.add_parser("operator")
    for name in ("minimum", "bond", "health", "slot"):
        operator.add_argument("--" + name, required=True)
    operator.add_argument("--scale", type=int, required=True)
    operator.add_argument("--block")
    intent = cmds.add_parser("intent")
    for name in ("amount", "minimum", "output", "bps", "offset", "deadline", "nonce"):
        intent.add_argument("--" + name, required=True)
    intent.add_argument("--scales", type=int, nargs=2, required=True)
    intent.add_argument("--block")
    intent.add_argument("--custody", type=Decimal, default=Decimal(0))
    perps = cmds.add_parser("perps")
    for name, count in (("trade", 3), ("margin", 3), ("leverage", 3), ("risk", 4),
                        ("funding", 3), ("liquidation", 4)):
        perps.add_argument("--" + name, nargs=count, required=True)
    perps.add_argument("--pool", nargs=3, metavar=("BALANCE", "FUNDING", "GENERAL"))
    referral = cmds.add_parser("referral")
    referral.add_argument("--scale", type=int, required=True)
    for name in ("amount", "claim-threshold", "direct-bps", "parent-bps"):
        referral.add_argument("--" + name, required=True)
    launchpad = cmds.add_parser("launchpad")
    launchpad.add_argument("--sale-scale", type=int, required=True)
    launchpad.add_argument("--payment-scale", type=int, required=True)
    launchpad.add_argument("--claim-inventory")
    for name in ("payment", "seed-payment", "seed-sale", "refund-payment", "refund-soft-cap"):
        launchpad.add_argument("--" + name, required=True)
    options = cmds.add_parser("options")
    options.add_argument("--scale", type=int, required=True)
    options.add_argument("--multiplier-bps", type=int, required=True)
    options.add_argument("--premium-bps", type=int, nargs=2, required=True)
    options.add_argument("--bump-bps", type=int, nargs=2, required=True)
    options.add_argument("--shout", type=Decimal, nargs=4, required=True)
    options.add_argument("--outperformance", type=Decimal, nargs=3, required=True)
    treasury = cmds.add_parser("options-treasury")
    treasury.add_argument("--baseline", type=json.loads, required=True)
    treasury.add_argument("--writer-balances", type=Decimal, nargs=4, default=[Decimal(0)] * 4)
    for name in ("shout", "outperformance"):
        treasury.add_argument("--" + name, type=Decimal, nargs=3, required=True,
                              metavar=("PREMIUM", "COLLATERAL", "PAYOUT"))
    cmds.add_parser("margin-evidence")
    margin = cmds.add_parser("margin")
    margin.add_argument("--scale", type=int, required=True)
    margin.add_argument("--custody", type=Decimal)
    for name in ("collateral", "exposure", "withdraw", "risk-weight", "threshold"):
        margin.add_argument("--" + name, required=True)
    farm_check = cmds.add_parser("farm-preflight")
    for name in ("stake", "unstake", "fund", "claim-slot", "unstake-slot"):
        farm_check.add_argument("--" + name, required=True)
    for name in ("stake-scale", "reward-scale"):
        farm_check.add_argument("--" + name, type=int, required=True)
    farm = cmds.add_parser("farm")
    delay = cmds.add_parser("farm-claim-delay")
    for command in (farm, delay):
        command.add_argument("--reward-scale", type=int, required=True)
        command.add_argument("--stake-index", type=Decimal, default=Decimal(0))
        command.add_argument("--stake-debt", type=Decimal, default=Decimal(0))
        command.add_argument("--fund-index", type=Decimal, default=Decimal(0))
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
    if args.command == "margin-evidence":
        try:
            validate_margin_evidence(sys.stdin.read())
        except (KeyError, TypeError, ValueError, ArithmeticError) as error:
            sys.exit(f"invalid margin smoke evidence: {error}")
        return
    if args.command == "preflight-balances":
        preflight_balances(args)
        return
    if args.command == "check-balances":
        check_balances(args)
        return
    if args.command == "split":
        results = split_amount(args.amount, args.bps, args.scale)
    elif args.command in ("launchpad", "referral", "perps", "intent", "operator", "rwa", "hook", "margin", "farm-preflight"):
        try:
            results = {"launchpad": launchpad_amounts, "referral": referral_amounts,
                       "perps": perps_amounts, "intent": intent_amounts, "farm-preflight": validate_farm_smoke,
                       "operator": validate_operator_smoke, "rwa": rwa_amounts,
                       "hook": hook_amounts, "margin": margin_amounts}[args.command](args)
            if results is None:
                return
        except ValueError as error:
            parser.error(f"invalid {args.command} smoke configuration: {error}")
    else:
        results = {"custody-shortfall": custody_shortfall, "seed": seed_shares, "topup": route_topup,
                   "bin-quote": bin_quote, "swap": route_swap, "basket": basket_roundtrip,
                   "options": option_amounts, "options-treasury": option_treasury, "xor-topup": xor_topup,
                   "farm": farm_rewards, "farm-claim-delay": farm_claim_delay}[args.command](args)
    print(" ".join(format(Decimal(value).normalize(), "f") for value in results))


if __name__ == "__main__":
    main()
