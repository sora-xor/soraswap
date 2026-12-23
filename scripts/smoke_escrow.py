"""Validate the escrow smoke and calculate the exact USDT balance and block window."""

import argparse
from decimal import Decimal, InvalidOperation, localcontext

from normalize_contract_view_response import canonical_numeric_text


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("amount")
    parser.add_argument("condition_code")
    parser.add_argument("offset")
    parser.add_argument("scale", type=int)
    parser.add_argument("--before", nargs=2, metavar=("BLOCK", "CUSTODY"))
    args = parser.parse_args()
    try:
        amount = Decimal(canonical_numeric_text(args.amount, "Quantity", "escrow amount"))
        condition = int(canonical_numeric_text(args.condition_code, "Int", "condition code"))
        offset = int(canonical_numeric_text(args.offset, "Int", "expiry offset"))
        if not amount or condition <= 0:
            raise ValueError("amount and condition code must be positive")
        if not 0 <= args.scale <= 28 or -amount.as_tuple().exponent > args.scale:
            raise ValueError("escrow amount exceeds the USDT asset scale")
        if offset < 2:
            raise ValueError("expiry must allow separate open and trigger blocks")
        if args.before is None:
            return
        block, balance = args.before
        height = int(canonical_numeric_text(block, "Int", "current block"))
        if height <= 0:
            raise ValueError("a positive current block height is required")
        expiry = canonical_numeric_text(str(height + offset), "Int", "escrow expiry")
        with localcontext() as context:
            # Allow a 512-bit mantissa, 28 fractional places and a carry.
            context.prec = 200
            custody = Decimal(balance)
            if not custody.is_finite() or custody < 0:
                raise ValueError("invalid escrow custody balance")
            funded = format((custody + amount).normalize(), "f")
            print(height + 2, expiry, canonical_numeric_text(funded, "Quantity", "funded custody"))
    except (InvalidOperation, ValueError) as error:
        parser.error(f"invalid conditional escrow smoke configuration: {error}")


if __name__ == "__main__":
    main()
