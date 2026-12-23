"""Reconcile the n3x round trip against the basket, reserves and ledger balances."""

from decimal import Decimal, ROUND_CEILING
import json
import re
import sys
from types import SimpleNamespace

from normalize_contract_view_response import canonical_numeric_text, parse_exact_json
from smoke_amounts import N3X_MAX_BASKET_TOTAL, basket_roundtrip

COINS = ("usdt", "usdc", "kusd", "n3x")


def wire(value):
    return canonical_numeric_text(format(Decimal(value).normalize(), "f"), "Quantity", "n3x amount")


def balance(value):
    # Account reads can retain zeroes after the last significant digit.
    if not isinstance(value, str) or not re.fullmatch(r"(?:0|[1-9][0-9]{0,153})(?:\.[0-9]{1,28})?", value):
        raise ValueError("invalid n3x smoke account balance")
    return Decimal(wire(value))


def validate_terms(deposits, targets, fees):
    if not any(deposits) or max(deposits) > N3X_MAX_BASKET_TOTAL:
        raise ValueError("at least one n3x deposit must be positive and each must be at most 10^46")
    if min(targets) < 0 or sum(targets) != 10000:
        raise ValueError("n3x targets must be nonnegative and sum to 10000")
    if any(not 0 <= fee < 10000 for fee in fees):
        raise ValueError("n3x fees must be between 0 and 9999 bps")


def plan(inputs, before_n3x):
    def vector(name, size, *, account=False, integers=()):
        values = inputs[name]
        if not isinstance(values, list) or len(values) != size:
            raise ValueError(f"invalid n3x {name}")
        if account:
            return [balance(v) for v in values]
        return [int(canonical_numeric_text(v, "Int", name)) if i in integers
                else Decimal(canonical_numeric_text(v, "Quantity", name))
                for i, v in enumerate(values)]

    scales = vector("scales", 4, integers=range(4))
    tolerance = int(canonical_numeric_text(inputs["tolerance_bps"], "Int", "tolerance_bps"))
    before = vector("mirror_before", 12, integers=(0, 5, 6, 9, 10, 11))
    deposits = vector("deposits", 3)
    reserves = vector("reserves_before", 5)
    signer = vector("signer_before", 3, account=True)
    custody = vector("custody_before", 3, account=True)
    validate_terms(deposits, before[9:], before[5:7])
    if before[0] != 1 or not 0 <= tolerance <= 10000 or any(not 0 <= s <= 28 for s in scales):
        raise ValueError("invalid n3x initialization, tolerance or scales")
    if reserves[3:] != before[7:9] or sum(reserves[:3]) > sum(reserves[3:]):
        raise ValueError("n3x fee reserves disagree with the accrued fees")
    basket = before[1:4]
    # Mint rounds down the net deposit. Redemption rounds down each gross
    # leg, and a full burn drains all three legs exactly.
    if before[4] > sum(basket) or (not before[4] and any(basket)):
        raise ValueError("n3x supply is inconsistent with its backing")
    for amounts in (reserves[:3], custody, [*basket, before[4]], [*signer, before_n3x]):
        if any(-value.as_tuple().exponent > scale for value, scale in zip(amounts, scales)):
            raise ValueError("n3x balance exceeds the asset scale")
    if any(amount > held for amount, held in zip(deposits, signer)):
        raise ValueError("insufficient signer balance for the n3x deposit")
    if any(held < coin + fee for held, coin, fee in zip(custody, basket, reserves)):
        raise ValueError("n3x custody does not cover the basket and unclaimed fees")

    minted, mint_fee, redeem_fee, *legs = basket_roundtrip(SimpleNamespace(
        scales=scales, tolerance=tolerance, basket=basket, deposits=deposits, supply=before[4],
        mint_bps=before[5], redeem_bps=before[6], fees=before[7:9], targets=before[9:],
    ))
    final_basket, cumulative, redeemed, payouts = legs[:3], legs[3:5], legs[5], legs[6:]
    # The net change in each coin must split between backing and unclaimed
    # fees. Previously claimed fees stay in the cumulative counters.
    fees = [fee + coin + added - paid - final for fee, coin, added, paid, final
            in zip(reserves, basket, deposits, payouts, final_basket)]
    signer_deposited = [s - d for s, d in zip(signer, deposits)]
    custody_deposited = [c + d for c, d in zip(custody, deposits)]
    return {
        "minted": wire(minted), "redeemed": wire(redeemed),
        "supply_minted": wire(before[4] + minted),
        "mint_fee": wire(mint_fee), "redeem_fee": wire(redeem_fee),
        "balance_minted": wire(before_n3x + minted),
        "mirror_after": list(map(wire, [1, *final_basket, *before[4:7], *cumulative, *before[9:]])),
        "payouts": list(map(wire, payouts)),
        "reserves_after": list(map(wire, [*fees, *cumulative])),
        "signer_deposited": list(map(wire, signer_deposited)),
        "custody_deposited": list(map(wire, custody_deposited)),
        "signer_redeemed": [wire(s + p) for s, p in zip(signer_deposited, payouts)],
        "custody_redeemed": [wire(c - p) for c, p in zip(custody_deposited, payouts)],
    }


def fund(inputs):
    """The hub deposit that raises the operator to the wanted n3x balance, or None."""
    mirror = inputs["mirror"]
    if not isinstance(mirror, list) or len(mirror) != 12 or not isinstance(inputs["scales"], list):
        raise ValueError("invalid n3x mirror or scales")
    held, wanted = balance(inputs["balance"]), balance(inputs["wanted"])
    scales = [int(canonical_numeric_text(v, "Int", "n3x scale")) for v in inputs["scales"]]
    initialized, mint_bps, redeem_bps, *targets = [
        int(canonical_numeric_text(mirror[i], "Int", "n3x mirror")) for i in (0, 5, 6, 9, 10, 11)]
    basket, supply, *fees = [
        [Decimal(canonical_numeric_text(v, "Quantity", "n3x mirror")) for v in mirror[1:4]],
        *(Decimal(canonical_numeric_text(mirror[i], "Quantity", "n3x mirror")) for i in (4, 7, 8))]
    if initialized != 1 or len(scales) != 4 or any(not 0 <= scale <= 28 for scale in scales):
        raise ValueError("invalid n3x initialization or scales")
    if held >= wanted:
        return None
    net = wanted - held
    for _attempt in range(64):
        deposits = [(net * target / (10000 - mint_bps)).quantize(Decimal(1).scaleb(-scale), rounding=ROUND_CEILING)
                    for target, scale in zip(targets, scales)]
        validate_terms(deposits, targets, (mint_bps, redeem_bps))
        try:
            minted = basket_roundtrip(SimpleNamespace(
                scales=scales, tolerance=int(inputs["tolerance_bps"]), basket=basket, deposits=deposits,
                supply=supply, mint_bps=mint_bps, redeem_bps=redeem_bps, fees=fees, targets=targets))[0]
        except ValueError:
            minted = Decimal(0)  # whole coins can leave a small deposit off the targets
        if minted >= wanted - held:
            return dict(zip(("usdt_in", "usdc_in", "kusd_in"), map(wire, deposits)))
        net *= 2
    raise ValueError("no n3x deposit within the basket targets reaches the wanted balance")


def bootstrap_mirror(inputs):
    """The mirror of a hub whose only deposit so far is the operator's bootstrap deposit."""
    mirror = inputs["mirror"]
    if not isinstance(mirror, list) or len(mirror) != 12:
        raise ValueError("invalid n3x mirror")
    deposit = fund({**inputs, "balance": "0", "mirror": ["1", *["0"] * 4, *mirror[5:7], "0", "0", *mirror[9:]]})
    if deposit is None:
        raise ValueError("bootstrap requires a positive operator n3x balance")
    # A full burn without a redemption fee pays out exactly the deposited basket.
    minted, mint_fee, *legs = basket_roundtrip(SimpleNamespace(
        scales=list(map(int, inputs["scales"])), tolerance=int(inputs["tolerance_bps"]), basket=[Decimal(0)] * 3,
        deposits=list(map(Decimal, deposit.values())), supply=Decimal(0), mint_bps=int(mirror[5]), redeem_bps=0,
        fees=[Decimal(0)] * 2, targets=list(map(int, mirror[9:]))))
    return list(map(wire, [1, *legs[-3:], minted, *mirror[5:7], mint_fee, 0, *mirror[9:]]))


def check_signer(inputs, forecast, opening, minted, burned=None):
    fee_coin = inputs["fee_coin"]
    if fee_coin not in ("", *COINS):
        raise ValueError("unknown n3x fee coin")
    # Only the configured fee coin can have additional signer debits. Its
    # custody transfers and the hub supply are still checked exactly.
    if minted < Decimal(forecast["minted"]):
        raise ValueError("n3x balance cannot cover the full burn")
    previous = [Decimal(0)] * 4
    for stage, actual, nominal in (("signer_deposited", minted, Decimal(forecast["balance_minted"])),
                                   ("signer_redeemed", burned, opening)):
        if actual is None:
            continue
        values = inputs[stage]
        if not isinstance(values, list) or len(values) != 3:
            raise ValueError(f"invalid {stage} balances")
        observed = [*map(balance, values), actual]
        expected = [*map(Decimal, forecast[stage]), nominal]
        for i, coin in enumerate(COINS):
            debit = expected[i] - observed[i]
            if (-observed[i].as_tuple().exponent > int(inputs["scales"][i]) or debit < previous[i]
                    or (coin != fee_coin and debit != 0)):
                raise ValueError(f"unexpected {stage} balance for {coin}")
            previous[i] = debit


def validate_evidence(report):
    views, balances, expected = report["view_results"], report["balances"], report["expectations"]
    inputs = views["n3x_roundtrip"]
    def amount(key):
        value = balances[key]
        if type(value) not in (int, Decimal) or Decimal(value).adjusted() > 153 or Decimal(value).as_tuple().exponent < -28:
            raise ValueError(f"invalid {key} balance")
        return Decimal(wire(value))

    start = amount("n3x_before")
    forecast = plan(inputs, start)
    check_signer(inputs, forecast, start, amount("n3x_after_mint"), amount("n3x_after_burn"))
    if inputs["supply_minted"] != forecast["supply_minted"]:
        raise ValueError("unexpected n3x total supply after mint")
    for name in ("payouts", "reserves_after", "custody_deposited", "custody_redeemed"):
        values = inputs[name]
        if not isinstance(values, list) or list(map(balance, values)) != list(map(Decimal, forecast[name])):
            raise ValueError(f"n3x {name} disagrees with the round trip")

    mirror = views["n3x_mirror_state"]
    if not isinstance(mirror, list) or len(mirror) != 12:
        raise ValueError("invalid n3x mirror")
    numbers = [views["n3x_quote_mint"],
               views["n3x_quote_redeem"], views["n3x_assert_initialized"],
               expected["expected_n3x_mint_fee"], expected["expected_n3x_redeem_fees"], *mirror]
    if (report["tx_hashes"].get("n3x_init_only_config") is not None
            or any(type(v) not in (int, Decimal) for v in numbers)
            or numbers != [Decimal(forecast["minted"]),
                           Decimal(forecast["redeemed"]), Decimal(forecast["mirror_after"][4]),
                           Decimal(forecast["mint_fee"]), Decimal(forecast["redeem_fee"]),
                           *map(Decimal, forecast["mirror_after"])]):
        raise ValueError("n3x quotes, fees, balances or mirror disagree with the round trip")


if __name__ == "__main__":
    try:
        if sys.argv[1:2] == ["inputs"] and len(sys.argv) == 10:
            deposits = [Decimal(canonical_numeric_text(value, "Quantity", f"SORASWAP_N3X_SMOKE_{coin}_IN"))
                        for coin, value in zip(("USDT", "USDC", "KUSD"), sys.argv[2:5])]
            terms = [int(canonical_numeric_text(value, "Int", "n3x basis points")) for value in sys.argv[5:]]
            validate_terms(deposits, terms[:3], terms[3:])
        elif sys.argv[1:] == ["plan"]:
            data = parse_exact_json(sys.stdin.read())
            print(json.dumps(plan(data, balance(data["balance_before"]))))
        elif sys.argv[1:] == ["fund"]:
            print(json.dumps(fund(parse_exact_json(sys.stdin.read()))))
        elif sys.argv[1:] == ["bootstrap"]:
            print(json.dumps(bootstrap_mirror(parse_exact_json(sys.stdin.read()))))
        elif sys.argv[1:] == ["signer"]:
            data = parse_exact_json(sys.stdin.read())
            start = balance(data["balance_before"])
            check_signer(data, plan(data, start), start, balance(data["balance_minted"]),
                         balance(data["balance_burned"]) if "balance_burned" in data else None)
        elif not sys.argv[1:]:
            validate_evidence(parse_exact_json(sys.stdin.read(), parse_float=Decimal))
        else:
            raise ValueError("expected inputs, plan, fund, bootstrap, signer or no arguments")
    except (KeyError, TypeError, ValueError, ArithmeticError, AttributeError, RecursionError) as error:
        sys.exit(f"invalid n3x smoke: {error}")
